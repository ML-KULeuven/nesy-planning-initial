#!/usr/bin/env python3
"""
sargrid.py -- emit a synthetic N x N SearchAndRescue instance in *PDDLGym's own
format*, so that sar2cpp.py can convert it with no changes at all.

PDDLGym ships only 6x6 SearchAndRescue grids (all seven levels). To test whether
the full, untruncated belief is tractable on a smaller board we have to generate
the smaller board ourselves. Everything here is a faithful downscaling of
searchandrescue_level1/problem0.pddl: same predicates, same 4-connectivity, same
object naming (f<r>-<c>f, wall<r>-<c>), same wall density (6/36 = 1/6), same
action-selection literals, same goal.

    python3 sargrid.py --n 4 --out grid4.pddl
"""
import argparse

DIRS = [(-1, 0, "up"), (1, 0, "down"), (0, -1, "left"), (0, 1, "right")]


def cell(r, c):
    return "f%d-%df" % (r, c)


def default_layout(n, seed=0, nwalls=None, person=None):
    """Walls, robot, hospital and the person's true cell for an n x n board.

    A faithful downscaling of problem0: wall density 1/6 (6 of 36 there),
    hospital in a corner, robot adjacent to it, the person several cells away.
    Walls are drawn in a fixed pseudo-random order and each is accepted only if
    the free region stays connected -- so no layout is ever a chokepoint the
    6x6 original does not have."""
    import random
    k = max(1, round(n * n / 6.0)) if nwalls is None else nwalls
    robot = (n - 2, n - 1)
    hospital = (n - 1, n - 1)
    person = (n - 1, 1) if person is None else person
    fixed = {robot, hospital, person}

    cand = [(r, c) for r in range(n) for c in range(n) if (r, c) not in fixed]
    random.Random(seed).shuffle(cand)

    walls = []
    for p in cand:
        if len(walls) >= k:
            break
        if connected(n, walls + [p]):
            walls.append(p)
    return sorted(walls), robot, hospital, person


def connected(n, walls):
    """Every non-wall cell reachable from the robot's start."""
    free = {(r, c) for r in range(n) for c in range(n)} - set(walls)
    start = next(iter(sorted(free)))
    seen, stack = {start}, [start]
    while stack:
        r, c = stack.pop()
        for dr, dc, _ in DIRS:
            p = (r + dr, c + dc)
            if p in free and p not in seen:
                seen.add(p)
                stack.append(p)
    return seen == free


def emit(n, walls, robot, hospital, person):
    L = ["(define (problem searchandrescue) (:domain searchandrescue)",
         "  (:objects"]
    for r in range(n):
        for c in range(n):
            L.append("\t%s - location" % cell(r, c))
    L.append("\thospital0 - hospital")
    L.append("\tperson0 - person")
    L.append("\trobot0 - robot")
    for (r, c) in walls:
        L.append("\twall%d-%d - wall" % (r, c))
    L.append("  )")
    L.append("  (:init ")

    # clear: every cell that is neither a wall nor occupied by the robot
    for r in range(n):
        for c in range(n):
            if (r, c) in walls or (r, c) == robot:
                continue
            L.append("\t(clear %s)" % cell(r, c))

    # 4-connectivity over the whole grid, including wall cells (PDDLGym emits
    # conn for every adjacent pair; walls are excluded by the `clear`
    # precondition of move-robot, not by connectivity)
    for r in range(n):
        for c in range(n):
            for dr, dc, d in DIRS:
                rr, cc = r + dr, c + dc
                if 0 <= rr < n and 0 <= cc < n:
                    L.append("\t(conn %s %s %s)" % (cell(r, c), cell(rr, cc), d))

    L.append("\t(dropoff )")
    L.append("\t(handsfree robot0)")
    L.append("\t(hospital-at hospital0 %s)" % cell(*hospital))
    for _, _, d in DIRS:
        L.append("\t(move %s)" % d)
    L.append("\t(person-at person0 %s)" % cell(*person))
    L.append("\t(pickup person0)")
    L.append("\t(robot-at robot0 %s)" % cell(*robot))
    for (r, c) in walls:
        L.append("\t(wall-at wall%d-%d %s)" % (r, c, cell(r, c)))
    L.append("  )")
    L.append("  (:goal (and")
    L.append("\t(person-at person0 %s)))" % cell(*hospital))
    L.append(")")
    return "\n".join(L) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--walls", type=int, default=None)
    ap.add_argument("--person", default=None, help="r,c of the person's true cell")
    a = ap.parse_args()

    pers = tuple(int(x) for x in a.person.split(',')) if a.person else None
    walls, robot, hospital, person = default_layout(a.n, a.seed, a.walls, pers)
    if not connected(a.n, walls):
        raise SystemExit("layout for n=%d is disconnected" % a.n)
    open(a.out, "w").write(emit(a.n, walls, robot, hospital, person))

    grid = [["." for _ in range(a.n)] for _ in range(a.n)]
    for (r, c) in walls:
        grid[r][c] = "#"
    grid[robot[0]][robot[1]] = "R"
    grid[hospital[0]][hospital[1]] = "H"
    grid[person[0]][person[1]] = "P"
    print("%dx%d  %d cells, %d walls, %d candidate cells"
          % (a.n, a.n, a.n * a.n, len(walls), a.n * a.n - len(walls)))
    for row in grid:
        print("  " + " ".join(row))


if __name__ == "__main__":
    main()
