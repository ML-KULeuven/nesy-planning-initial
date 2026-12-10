#!/usr/bin/env python3
"""
sar2cpp.py -- convert a PDDLGym SearchAndRescue instance into a conformant
probabilistic planning problem readable by BOTH Probabilistic-FF and P-CPCES.

The robot must rescue a person whose location it does not know, inferred from an
image, with no sensing during execution. The uncertainty is a single categorical
over grid cells -- the cheapest possible structure for both planners.

Every change relative to the PDDLGym original is recorded and printed; see
--report.
"""
import argparse, json, os, re, sys

DEV = []            # deviations from the PDDLGym original
def dev(tag, text):
    DEV.append((tag, text))


# ---------------------------------------------------------------- parsing
def read(path):
    return open(path).read()


def facts(block):
    """All top-level (...) s-expressions in an :init / :objects block."""
    out, depth, cur = [], 0, ""
    for ch in block:
        if ch == "(":
            depth += 1
        if depth > 0:
            cur += ch
        if ch == ")":
            depth -= 1
            if depth == 0:
                out.append(" ".join(cur.split()))
                cur = ""
    return out


def typed_objects(body):
    """Parse a PDDL :objects body: `a b c - type` groups, NOT s-expressions."""
    toks = body.replace("\n", " ").split()
    out, pending = [], []
    i = 0
    while i < len(toks):
        t = toks[i]
        if t == "-":
            ty = toks[i + 1]
            out += [(n, ty) for n in pending]
            pending = []
            i += 2
        else:
            pending.append(t)
            i += 1
    return out


def inner(sec, name):
    """Strip the (:name ... ) wrapper, leaving just the body."""
    return sec[sec.index("(:%s" % name) + len(name) + 2:-1]


def section(text, name):
    i = text.index("(:%s" % name)
    d = 0
    for j in range(i, len(text)):
        if text[j] == "(":
            d += 1
        elif text[j] == ")":
            d -= 1
            if d == 0:
                return text[i:j + 1]
    raise ValueError(name)


# ---------------------------------------------------------------- domain
DOMAIN = """(define (domain searchandrescue)
  (:requirements :strips :typing)
  (:types robot person wall hospital location direction)
  (:constants down - direction left - direction right - direction up - direction)

  (:predicates (conn ?v0 - location ?v1 - location ?v2 - direction)
	(clear ?v0 - location)
	(robot-at ?v0 - robot ?v1 - location)
	(person-at ?v0 - person ?v1 - location)
	(wall-at ?v0 - wall ?v1 - location)
	(hospital-at ?v0 - hospital ?v1 - location)
	(carrying ?v0 - robot ?v1 - person)
	(handsfree ?v0 - robot))

  ;; DEVIATION 1: the action-selection literals (move ?dir), (pickup ?person)
  ;; and (dropoff) are removed. They are PDDLGym's way of exposing the action
  ;; choice through the gym API, not part of the planning problem. (dropoff) is
  ;; also 0-ary, which PFF mishandles in constraint renormalisation.

  ;; move-robot keeps genuine preconditions: conn is static, and robot-at and
  ;; clear are CERTAIN (the robot's position is known and evolves
  ;; deterministically; only the person's location is uncertain).
  (:action move-robot
	:parameters (?robot - robot ?from - location ?to - location ?dir - direction)
	:precondition (and (conn ?from ?to ?dir)
		(robot-at ?robot ?from)
		(clear ?to))
	:effect (and
		(not (robot-at ?robot ?from))
		(robot-at ?robot ?to)
		(not (clear ?to))
		(clear ?from)))

  ;; DEVIATION 2: (person-at ?person ?loc) and (handsfree ?robot) move from the
  ;; precondition into a conditional effect. Both are uncertain, and conformant
  ;; planners require preconditions to hold with CERTAINTY in every possible
  ;; world -- with them as preconditions no pickup is ever applicable. As a
  ;; conditional effect the action is always executable and no-ops where the
  ;; person is not: exactly "attempt a pickup here". (robot-at ?robot ?loc)
  ;; stays a precondition -- it is certain, and it prunes the ground actions to
  ;; the cell the robot is actually in.
  (:action pickup-person
	:parameters (?robot - robot ?person - person ?loc - location)
	:precondition (and (robot-at ?robot ?loc))
	:effect (when (and (person-at ?person ?loc) (handsfree ?robot))
		(and (not (person-at ?person ?loc))
		     (not (handsfree ?robot))
		     (carrying ?robot ?person))))

  ;; DEVIATION 3: same treatment for (carrying ?robot ?person), which is
  ;; uncertain because it depends on whether an earlier blind pickup succeeded.
  (:action dropoff-person
	:parameters (?robot - robot ?person - person ?loc - location)
	:precondition (and (robot-at ?robot ?loc))
	:effect (when (carrying ?robot ?person)
		(and (person-at ?person ?loc)
		     (handsfree ?robot)
		     (not (carrying ?robot ?person)))))
)
"""


# ---------------------------------------------------------------- belief
def belief(cells, true_cell, peak, decay):
    """A plausible CNN output: mass concentrated on the true cell, decaying with
    grid distance. Normalised over `cells` so it is a proper categorical -- both
    planners require the members of a group to sum to 1 (neither renormalises)."""
    def rc(c):
        m = re.match(r"f(\d+)-(\d+)f", c)
        return int(m.group(1)), int(m.group(2))
    r0, c0 = rc(true_cell)
    w = {}
    for c in cells:
        r, cc = rc(c)
        d = abs(r - r0) + abs(cc - c0)
        w[c] = peak * (decay ** d)
    tot = sum(w.values())
    q = {c: round(v / tot, 6) for c, v in w.items()}
    # DEVIATION 7: the categorical is rounded to 6dp for the PDDL file, then the
    # largest entry absorbs the rounding residual so the group sums to EXACTLY 1.
    # Neither planner renormalises a multi group; PFF warns and P-CPCES would
    # silently use unnormalised weights.
    top = max(q, key=q.get)
    q[top] = round(q[top] + (1.0 - sum(q.values())), 6)
    return q


# ---------------------------------------------------------------- emit
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem", required=True)
    ap.add_argument("--tau", type=float, default=0.6)
    ap.add_argument("--peak", type=float, default=1.0)
    ap.add_argument("--decay", type=float, default=0.35)
    ap.add_argument("--outdir", default=".")
    ap.add_argument("--report", default=None)
    ap.add_argument("--probs", default=None,
                    help="JSON {cell: p} from the CNN; replaces the simulated "
                         "belief. This is the real :neural-init.")
    ap.add_argument("--constrain-walls", action="store_true",
                    help="emit :neural-init over ALL cells (walls included) and "
                         "let :constraints exclude the wall cells, instead of "
                         "filtering them out by hand (replaces D4)")
    a = ap.parse_args()

    txt = read(a.problem)
    objs = typed_objects(inner(section(txt, "objects"), "objects"))
    init = facts(inner(section(txt, "init"), "init"))
    goal = section(txt, "goal")

    locations = [n for n, ty in objs if ty == "location"]
    if not locations:                       # locations may be declared bare
        locations = sorted({w for f in init for w in f.split()
                            if re.fullmatch(r"f\d+-\d+f", w)})
    walls = [f.split()[2].rstrip(")") for f in init if f.startswith("(wall-at")]
    true_cell = [f.split()[2].rstrip(")") for f in init if f.startswith("(person-at")][0]
    robot_cell = [f.split()[2].rstrip(")") for f in init if f.startswith("(robot-at")][0]

    # DEVIATION 4: candidate cells exclude walls -- a person cannot be inside a
    # wall, and dropping them shrinks the categorical from 36 to 30.
    if a.constrain_walls:
        # D4' -- the network does not know where the walls are. It predicts over
        # EVERY cell; the wall cells are removed by :constraints, and the planner
        # renormalises. This is conditioning done by the language rather than by
        # the converter.
        cells = list(locations)
        dev("D4'", "person's location ranges over ALL %d cells; the %d wall cells "
                   "are excluded by :constraints, not by preprocessing"
                   % (len(cells), len(walls)))
    else:
        cells = [c for c in locations if c not in walls]
        dev("D4", "person's location ranges over the %d non-wall cells "
                  "(of %d); wall cells excluded as physically impossible"
                  % (len(cells), len(locations)))

    if a.probs:
        # DEVIATION 5': the distribution is the softmax of a trained CNN reading
        # the rendered scene -- not a simulation. Cells the network scored but
        # which are not candidates here are dropped and the rest renormalised.
        q = json.load(open(a.probs))
        missing = [c for c in cells if c not in q]
        if missing:
            sys.exit("--probs is missing cells: %s" % " ".join(missing))
        tot = sum(q[c] for c in cells)
        p = {c: round(q[c] / tot, 6) for c in cells}
        top = max(p, key=p.get)
        p[top] = round(p[top] + (1.0 - sum(p.values())), 6)
        dev("D5'", "the categorical is a trained CNN's softmax over the %d cells "
                   "(source %s), not a simulated belief"
                   % (len(cells), os.path.basename(a.probs)))
    else:
        p = belief(cells, true_cell, a.peak, a.decay)
    prior = dict(p)
    # DEVIATION 5: the ground-truth (person-at person0 <cell>) is replaced by the
    # network's distribution. This IS :neural-init.
    dev("D5", "replaced the ground-truth fact (person-at person0 %s) with a "
              "cpt/multi categorical over %d cells (this is :neural-init); "
              "top cell %s at p=%.4f"
              % (true_cell, len(cells), max(p, key=p.get), max(p.values())))

    kept = [f for f in init
            if not f.startswith(("(move ", "(pickup ", "(dropoff", "(person-at"))]
    dropped = [f for f in init if f.startswith(("(move ", "(pickup ", "(dropoff"))]
    dev("D1", "removed %d action-selection literals from :init: %s"
              % (len(dropped), " ".join(sorted(set(dropped)))))

    # DEVIATION 6: a probability threshold is added to the goal (PFF/P-CPCES
    # syntax). The PDDLGym goal is otherwise unchanged.
    gtxt = " ".join(goal.split())
    gbody = gtxt[len("(:goal"):].strip()[:-1].strip()
    dev("D6", "goal unchanged except for the added threshold tau=%.2f" % a.tau)

    L = ["(define (problem searchandrescue)", "  (:domain searchandrescue)"]
    L.append("  (:objects")
    for n, ty in objs:
        L.append("\t%s - %s" % (n, ty))
    L.append("  )")
    L.append("  (:init")
    L.append("\t;; ---- known from the image: walls, hospital, robot, connectivity ----")
    for f in kept:
        L.append("\t" + f)
    L.append("")
    L.append("\t;; ---- :neural-init  (ground truth was %s) ----" % true_cell)
    for c in sorted(cells, key=lambda c: -p[c]):
        L.append("\t(cpt (person-at person0 %s) %.6f)" % (c, p[c]))
    L.append("\t;; ---- :constraints : the person is in exactly one cell ----")
    L.append("\t(multi " + " ".join("(person-at person0 %s)" % c
                                    for c in sorted(cells, key=lambda c: -p[c])) + ")")
    if a.constrain_walls:
        # PFF rejects a unit clause over a single negated fact ("initial OR
        # constraint simplifies to one negated fact"), so "nobody is inside a
        # wall" is written as the equivalent positive disjunction over the
        # non-wall cells. Together with the multi group (exactly one cell holds)
        # this forces that cell to be a free one.
        free = [c for c in sorted(cells, key=lambda c: -p[c]) if c not in walls]
        L.append("\t;; ---- :constraints : nobody is inside a wall ----")
        L.append("\t(or " + " ".join("(person-at person0 %s)" % c
                                     for c in free) + ")")
    L.append("  )")
    L.append("  (:goal %.4f %s)" % (a.tau, gbody))
    L.append(")")

    os.makedirs(a.outdir, exist_ok=True)
    open(os.path.join(a.outdir, "sar_domain.pddl"), "w").write(DOMAIN)
    open(os.path.join(a.outdir, "sar_problem.pddl"), "w").write("\n".join(L) + "\n")

    rep = ["# Deviations from the PDDLGym original (%s)\n" % os.path.basename(a.problem)]
    for tag, t in DEV:
        rep.append("- **%s** %s" % (tag, t))
    rep.append("\n- **D2/D3** uncertain preconditions of `pickup-person` and "
               "`dropoff-person` rewritten as conditional effects (see comments "
               "in `sar_domain.pddl`).")
    rep.append("\nGround truth for checking the plan: person at `%s`, robot starts "
               "at `%s`, hospital `%s`." %
               (true_cell, robot_cell,
                [f.split()[2].rstrip(")") for f in init if f.startswith("(hospital-at")][0]))
    text = "\n".join(rep) + "\n"
    if a.report:
        open(a.report, "w").write(text)
    print(text)
    if a.constrain_walls:
        # The exact effect of the constraint: a categorical conditioned on a set
        # of excluded outcomes is just the survivors renormalised.
        surv = {c: v for c, v in prior.items() if c not in walls}
        z = sum(surv.values())
        post = {c: v / z for c, v in surv.items()}
        lines = ["", "| cell | | network prior | after :constraints |",
                 "|---|---|---|---|"]
        for c in sorted(prior, key=lambda c: -prior[c]):
            if c in walls:
                lines.append("| `%s` | WALL | %.4f | **0** |" % (c, prior[c]))
            else:
                lines.append("| `%s` | | %.4f | %.4f |" % (c, prior[c], post[c]))
        lines.append("")
        lines.append("Mass the network put on impossible cells: **%.4f** (%.1f%%), "
                     "redistributed over the %d surviving cells."
                     % (1 - z, 100 * (1 - z), len(surv)))
        lines.append("Top cell `%s`: %.4f -> **%.4f**."
                     % (max(post, key=post.get), prior[max(post, key=post.get)],
                        max(post.values())))
        tbl = "\n".join(lines) + "\n"
        print(tbl)
        if a.report:
            open(a.report, "a").write("\n## What `:constraints` does to the network's output\n" + tbl)
    top = sorted(p.items(), key=lambda kv: -kv[1])[:6]
    print("belief (top 6): " + "  ".join("%s=%.3f" % t for t in top), file=sys.stderr)
    print("cumulative: " + "  ".join(
        "%.3f" % sum(v for _, v in sorted(p.items(), key=lambda kv: -kv[1])[:k])
        for k in (1, 2, 3, 5, 8)), file=sys.stderr)


if __name__ == "__main__":
    main()
