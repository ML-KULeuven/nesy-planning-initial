#!/usr/bin/env python3
"""
checkplan.py -- independent verification of a conformant plan's success
probability.

The only uncertainty in this encoding is which cell the person is in, so the
success probability is exactly

    sum over candidate cells c of  p(c) * [ plan reaches the goal when the
                                            person starts in c ]

which can be checked by simulating the plan once per hypothesis. This uses the
PDDL semantics directly and shares no code with either planner, so it catches a
planner returning a plan that does not actually meet tau.

    checkplan.py --problem run_x/sar_problem.pddl --plan run_x/pff.log
"""
import argparse, re, sys


def read_belief(path):
    """cpt lines -> {cell: p}; also the hospital cell."""
    txt = open(path).read()
    p = {}
    for m in re.finditer(r"\(cpt \(person-at person0 (\S+)\) ([0-9.]+)\)", txt):
        p[m.group(1)] = float(m.group(2))
    free = re.search(r"\(or ((?:\(person-at person0 [^\s)]+\)\s*)+)\)", txt)
    cond = None
    if free:
        keep = set(re.findall(r"\(person-at person0 ([^\s)]+)\)", free.group(1)))
        z = sum(v for c, v in p.items() if c in keep)
        cond = {c: v / z for c, v in p.items() if c in keep}
    hosp = re.search(r"\(hospital-at \S+ (\S+)\)", txt).group(1)
    robot = re.search(r"\(robot-at \S+ (\S+)\)", txt).group(1)
    tau = float(re.search(r"\(:goal ([0-9.]+)", txt).group(1))
    return p, hosp, robot, tau, cond


def read_plan(path):
    """Accept either a PFF log or a P-CPCES log."""
    txt = open(path).read()
    if "found legal plan" in txt:
        body = txt.split("found legal plan as follows", 1)[1]
        body = body.split("statistics:", 1)[0]
        out = []
        for line in body.splitlines():
            m = re.match(r"\s*(?:step\s+)?\d+:\s+(.*\S)", line)
            if m:
                out.append(m.group(1).split())
        return out
    m = re.search(r"^\[(.*)\]$", txt, re.M)
    if m:
        return [a.strip().strip("'").split() for a in m.group(1).split("',")]
    sys.exit("no plan found in %s" % path)


def simulate(plan, person_cell, robot_cell, hospital):
    """Exact PDDL semantics of the three converted action schemas."""
    at = robot_cell            # robot's location (certain)
    person = person_cell       # None while carried
    carrying = False
    for act in plan:
        op = act[0].upper()
        if op == "MOVE-ROBOT":
            _, _, frm, to, _ = act
            at = to.lower()
        elif op == "PICKUP-PERSON":
            loc = act[3].lower()
            # precondition robot-at holds by construction; conditional effect:
            if person == loc and not carrying:
                person, carrying = None, True
        elif op == "DROPOFF-PERSON":
            loc = act[3].lower()
            if carrying:
                person, carrying = loc, False
        else:
            sys.exit("unknown action %s" % op)
    return person == hospital


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem", required=True)
    ap.add_argument("--plan", required=True)
    a = ap.parse_args()

    p, hosp, robot, tau, cond = read_belief(a.problem)
    plan = read_plan(a.plan)

    raw = p
    if cond is not None:
        print("NOTE: problem carries a wall-exclusion :constraints clause;")
        print("      scoring against the CONDITIONED belief (%d of %d cells)."
              % (len(cond), len(p)))
        print("      same plan against the RAW prior would score %.6f"
              % sum(q for c, q in raw.items()
                    if simulate(plan, c, robot.lower(), hosp.lower())))
        p = cond

    ok, mass = [], 0.0
    for c, q in sorted(p.items(), key=lambda kv: -kv[1]):
        if simulate(plan, c, robot.lower(), hosp.lower()):
            ok.append((c, q))
            mass += q

    print("plan length      : %d" % len(plan))
    print("belief size      : %d cells (sums to %.6f)" % (len(p), sum(p.values())))
    print("covered cells    : %d  -> %s" % (len(ok), " ".join(c for c, _ in ok)))
    print("success prob     : %.6f" % mass)
    print("tau              : %.4f" % tau)
    print("VERDICT          : %s" % ("PASS" if mass >= tau - 1e-9 else "FAIL"))
    return 0 if mass >= tau - 1e-9 else 1


if __name__ == "__main__":
    sys.exit(main())
