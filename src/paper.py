#!/usr/bin/env python3
"""
paper.py -- reproduce the experimental results of the AAAI-SMT 2027 paper.

  Figure 1a  intro_SAR_scene.pdf   the rendered scene of test instance v3_1
  Figure 2   A_scene .. E_plan_pcpces.pdf   neurosymbolic conformant planning,
             end to end, on test instance v2_1 at tau = 0.60

Pipeline for Figure 2:

  image --CNN--> belief over all 16 cells               (:neural-init)
        --sar2cpp --constrain-walls--> prior + posterior (:constraints)
        --sar2cpp--> conditioned problem for the planners
        --Probabilistic-FF, P-CPCES--> plans
        --checkplan--> P(success) re-computed by replaying each plan
        --sarviz--> the five panels

The numbers behind the figures (belief, posterior, plans, success probability)
are compared with expected/expected.json; the script exits non-zero on any
mismatch.

    python3 src/paper.py --out results
"""
import argparse, json, os, re, shutil, subprocess, sys, time

import numpy as np

SRC = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(SRC)
sys.path.insert(0, SRC)
from sargrid import emit                          # noqa: E402
from sarcnn_torch import belief_for               # noqa: E402
from checkplan import read_belief, read_plan, simulate   # noqa: E402

PFF = os.path.join(ROOT, "planners", "probabilistic-ff", "ff")
CACHET = os.path.join(ROOT, "planners", "probabilistic-ff", "Cachet-1.21-wmc", "cachet")
PCPCES = os.path.join(ROOT, "planners", "probabilistic-cpces")
DATA = os.path.join(ROOT, "data", "sar4.npz")
CKPT = os.path.join(ROOT, "data", "cnn_step28.pt")
EXPECTED = os.path.join(ROOT, "expected", "expected.json")
TAU, CAP = 0.60, 60


# ------------------------------------------------------------ instance selection
# Test instances are taken from the test split IN DATASET ORDER, first matches
# first, one per base board (three per criterion, as in the full experiment):
#   v2  hospital in a corner, robot at Manhattan distance 1 from it, person at 2
#   v3  hospital anywhere,    robot at distance 2,                  person at 2
def parse_spec(spec):
    w, r, h, p = spec.split("|")
    walls = [(int(t[0]), int(t[1])) for t in w[1:].split(",") if t]
    pt = lambda s: tuple(int(v) for v in s[1:].split(","))
    return walls, pt(r), pt(h), pt(p)


def select(d, per=3):
    n = int(d["n"])
    manh = lambda a, b: abs(a[0] - b[0]) + abs(a[1] - b[1])
    rules = {
        "v2": lambda r, h, p: (h[0] in (0, n - 1) and h[1] in (0, n - 1)
                               and manh(r, h) == 1 and manh(p, h) == 2),
        "v3": lambda r, h, p: manh(r, h) == 2 and manh(p, h) == 2,
    }
    out, taken, groups = {}, set(), set()
    for v in ("v2", "v3"):
        k = 0
        for i in np.flatnonzero(d["split"] == 2):
            spec, g = str(d["spec"][i]), int(d["group"][i])
            if spec in taken or g in groups:
                continue
            walls, robot, hosp, person = parse_spec(spec)
            if rules[v](robot, hosp, person):
                k += 1
                out["%s_%d" % (v, k)] = (int(i), walls, robot, hosp, person)
                taken.add(spec); groups.add(g)
                if k == per:
                    break
    return out


# ------------------------------------------------------------ planners
def run(cmd, log, cwd, env=None):
    t = time.time()
    try:
        r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True,
                           text=True, timeout=CAP)
        txt = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        txt = "TIMEOUT after %d s -- no plan returned\n" % CAP
    open(log, "w").write(txt)
    return time.time() - t


def run_pff(wd):
    env = dict(os.environ, PFF_CACHET=CACHET)
    return run([PFF, "-p", wd + "/", "-o", "sar_domain.pddl",
                "-f", "sar_problem.pddl"], os.path.join(wd, "pff.log"), wd, env)


def run_pcpces(wd):
    # P-CPCES resolves its helper binaries relative to its own directory. It
    # shuffles candidate tags with an unseeded `random`; seed it so that reruns
    # are repeatable (different seeds can give different, equally good plans).
    for f in ("sar_domain.pddl", "sar_problem.pddl"):
        shutil.copy(os.path.join(wd, f), os.path.join(PCPCES, f))
    argv = ["conformant_probability_planning.py",
            "-d", "sar_domain.pddl", "-i", "sar_problem.pddl", "-p", "ff"]
    boot = ("import random, runpy, sys; random.seed(0); sys.argv = %r; "
            "sys.path.insert(0, '.'); runpy.run_path(sys.argv[0], run_name='__main__')" % argv)
    env = dict(os.environ, PYTHONHASHSEED="0")
    return run([sys.executable, "-c", boot], os.path.join(wd, "pcpces.log"), PCPCES, env)


# ------------------------------------------------------------ numbers
def numbers(belief_json, constrained, planned, logs):
    """Everything the figure shows, read back from the files that produced it."""
    prior, _, _, _, post = read_belief(constrained)
    seen, hosp, robot, tau, _ = read_belief(planned)
    out = {"belief": {c: round(v, 6) for c, v in json.load(open(belief_json)).items()},
           "prior": prior, "posterior": {c: round(v, 6) for c, v in post.items()},
           "planner_belief": seen, "tau": tau, "plans": {}}
    for name, log in logs.items():
        txt = open(log).read()
        if "found legal plan" not in txt and "find a valid plan" not in txt:
            out["plans"][name] = None
            continue
        plan = read_plan(log)
        mass = sum(v for c, v in seen.items() if simulate(plan, c.lower(), robot, hosp))
        out["plans"][name] = {
            "actions": [" ".join(a).lower() for a in plan],
            "pickup_sites": len({tuple(a) for a in plan if a[0].upper() == "PICKUP-PERSON"}),
            "p_success": round(mass, 4)}
    return out


def compare(got, exp, tol=1e-4):
    """-> (mismatches, notes). A different plan of the same length, with the
    same pickup sites and success probability, is a note, not a mismatch."""
    bad, notes = [], []
    for key in ("belief", "prior", "posterior", "planner_belief"):
        for c, v in exp[key].items():
            if abs(got[key].get(c, -1) - v) > tol:
                bad.append("%s[%s]: got %s, expected %s" % (key, c, got[key].get(c), v))
    for name, e in exp["plans"].items():
        g = got["plans"].get(name)
        if (g is None) != (e is None):
            bad.append("%s: plan %s, expected %s" % (name, g and "found", e and "found"))
        elif e and g["actions"] != e["actions"]:
            same = (len(g["actions"]) == len(e["actions"])
                    and g["pickup_sites"] == e["pickup_sites"]
                    and abs(g["p_success"] - e["p_success"]) <= tol)
            msg = "%s: got %s (P=%.4f), paper has %s (P=%.4f)" % (
                name, g["actions"], g["p_success"], e["actions"], e["p_success"])
            (notes if same else bad).append(msg)
    return bad, notes


# ------------------------------------------------------------ main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, "results"))
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    figs = os.path.join(out, "figures")
    os.makedirs(figs, exist_ok=True)
    py = lambda script, *args: subprocess.run(
        [sys.executable, os.path.join(SRC, script), *args],
        check=True, capture_output=True, text=True)

    d = np.load(DATA)
    n = int(d["n"])
    inst = select(d)
    exp = json.load(open(EXPECTED))

    # ---- Figure 1a: the intro scene
    row, walls, robot, hosp, person = inst["v3_1"]
    wd = os.path.join(out, "v3_1"); os.makedirs(wd, exist_ok=True)
    open(os.path.join(wd, "board.pddl"), "w").write(emit(n, walls, robot, hosp, person))
    py("sarviz.py", "--problem", os.path.join(wd, "board.pddl"), "--outdir", wd)
    shutil.copy(os.path.join(wd, "A_scene.pdf"), os.path.join(figs, "intro_SAR_scene.pdf"))
    print("Figure 1a  instance v3_1 (test row %d)" % row)

    # ---- Figure 2
    row, walls, robot, hosp, person = inst["v2_1"]
    wd = os.path.join(out, "v2_1"); os.makedirs(wd, exist_ok=True)
    board = os.path.join(wd, "board.pddl")
    open(board, "w").write(emit(n, walls, robot, hosp, person))
    print("Figure 2   instance v2_1 (test row %d), tau = %.2f" % (row, TAU))

    bj = os.path.join(wd, "belief.json")
    json.dump(belief_for(CKPT, d["X"][row], n), open(bj, "w"), indent=1)
    print("  belief      CNN checkpoint %s" % os.path.basename(CKPT))

    cdir, pdir = os.path.join(wd, "constrained"), os.path.join(wd, "planning")
    py("sar2cpp.py", "--problem", board, "--tau", str(TAU), "--probs", bj,
       "--constrain-walls", "--outdir", cdir)
    py("sar2cpp.py", "--problem", board, "--tau", str(TAU), "--probs", bj,
       "--outdir", pdir)
    print("  conditioned on :constraints (wall cells)")

    for name, fn in (("Probabilistic-FF", run_pff), ("P-CPCES", run_pcpces)):
        print("  %-17s %.1f s" % (name, fn(pdir)))

    logs = {"Probabilistic-FF": os.path.join(pdir, "pff.log"),
            "P-CPCES": os.path.join(pdir, "pcpces.log")}
    py("sarviz.py", "--problem", board,
       "--belief", os.path.join(cdir, "sar_problem.pddl"),
       "--scored-belief", os.path.join(pdir, "sar_problem.pddl"),
       "--plan", logs["Probabilistic-FF"], "--plan2", logs["P-CPCES"],
       "--cap", str(CAP), "--outdir", wd)
    for p in ("A_scene", "B_prior", "C_posterior", "D_plan_pff", "E_plan_pcpces"):
        shutil.copy(os.path.join(wd, p + ".pdf"), os.path.join(figs, p + ".pdf"))

    got = numbers(bj, os.path.join(cdir, "sar_problem.pddl"),
                  os.path.join(pdir, "sar_problem.pddl"), logs)
    got["instances"] = {"v2_1": inst["v2_1"][0], "v3_1": inst["v3_1"][0]}
    json.dump(got, open(os.path.join(out, "numbers.json"), "w"), indent=1)

    # ---- check
    print()
    for name, p in got["plans"].items():
        print("  %-17s %s" % (name, "no plan within %d s" % CAP if p is None else
              "%d steps, %d pickup site(s), P(success) = %.4f"
              % (len(p["actions"]), p["pickup_sites"], p["p_success"])))
    bad, notes = compare(got, exp)
    if got["instances"] != exp["instances"]:
        bad.insert(0, "instance rows %s, expected %s" % (got["instances"], exp["instances"]))
    print()
    for m in notes:
        print("NOTE equally good plan, different actions -- " + m)
    if bad:
        print("MISMATCH with the paper:")
        for b in bad:
            print("  " + b)
        sys.exit(1)
    print("OK: all numbers match the paper.")
    print("Figures: %s  (compare with expected/figures/)" % figs)


if __name__ == "__main__":
    main()
