#!/usr/bin/env python3
"""
sardata.py -- build the labelled image dataset for the person-location CNN.

Input  : a rendered SearchAndRescue board (sarrender.py)
Label  : the person's cell, as an index r*n + c in [0, n*n)

PDDLGym's own instances are unusable as training data: all twenty level-1
problems place the person at f5-2f, so the label is constant. Boards are
therefore generated here.

Splitting is done at the level of the BASE BOARD, not the image. Every image
derived from one base board -- the robot sweep, the person sweep, the wall
resamples -- lands in the same split. An image-level split would put 13 of a
scene's 14 robot positions in train and the 14th in test, which measures "new
robot position, known scene" rather than "new scene". A small slice of the
training groups is additionally held out as `seen` so both numbers can be
reported and the gap between them inspected.

Every axis is varied, and deliberately varied *independently* as well as
jointly, so the network cannot latch onto a spurious correlation:

  robot   the board is frozen and only the robot moves
  person  the board is frozen and only the person moves
  walls   robot, person and hospital are frozen and the walls are resampled
  all     everything is resampled together

The person is never placed on the robot's cell, matching the planning instances.
It may share the hospital cell -- that is physically possible and it keeps every
cell reachable as a label.

    python3 sardata.py --n 4 --px 64 --samples 24000 --out data/sar4.npz
"""
import argparse, os, sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sarrender import Board, render
from sargrid import connected


def sample_walls(rng, n, nwalls, keep_free):
    """nwalls cells, none of them in keep_free, leaving the free region connected."""
    cand = [(r, c) for r in range(n) for c in range(n) if (r, c) not in keep_free]
    rng.shuffle(cand)
    walls = []
    for p in cand:
        if len(walls) >= nwalls:
            break
        if connected(n, walls + [p]):
            walls.append(p)
    return walls


def sample_board(rng, n, nwalls):
    cells = [(r, c) for r in range(n) for c in range(n)]
    robot = cells[rng.integers(len(cells))]
    hospital = cells[rng.integers(len(cells))]
    while hospital == robot:
        hospital = cells[rng.integers(len(cells))]
    person = cells[rng.integers(len(cells))]
    while person == robot:
        person = cells[rng.integers(len(cells))]
    walls = sample_walls(rng, n, nwalls, {robot, hospital, person})
    return Board(n=n, walls=walls, robot=robot, hospital=hospital, person=person)


def free_cells(b, exclude=()):
    walls = set(b.walls)
    return [(r, c) for r in range(b.n) for c in range(b.n)
            if (r, c) not in walls and (r, c) not in exclude]


def variants(rng, base, family, nwalls):
    """One family of variations around a base board."""
    n = base.n
    if family == "robot":
        # the board is frozen; only the robot moves. The label is constant
        # across the whole family, which is exactly what teaches the network to
        # ignore the robot.
        return [base._replace(robot=p)
                for p in free_cells(base, exclude={base.person})]
    if family == "person":
        # the board is frozen; only the person moves -- every label, same scene
        return [base._replace(person=p)
                for p in free_cells(base, exclude={base.robot})]
    if family == "walls":
        out = []
        for _ in range(6):
            w = sample_walls(rng, n, nwalls,
                             {base.robot, base.hospital, base.person})
            out.append(base._replace(walls=w))
        return out
    return [sample_board(rng, n, nwalls) for _ in range(8)]


def spec_of(b):
    """Canonical string identifying a board exactly."""
    return ("W%s|R%d,%d|H%d,%d|P%d,%d"
            % (",".join("%d%d" % w for w in sorted(b.walls)),
               b.robot[0], b.robot[1], b.hospital[0], b.hospital[1],
               b.person[0], b.person[1]))


def build(n, px, samples, nwalls, seed):
    rng = np.random.default_rng(seed)
    families = ["robot", "person", "walls", "all"]
    boards, fams, groups = [], [], []
    seen = set()
    gid = 0
    while len(boards) < samples:
        base = sample_board(rng, n, nwalls)
        for f in families:
            for b in variants(rng, base, f, nwalls):
                sp = spec_of(b)
                if sp in seen:            # exact duplicates are dropped
                    continue
                seen.add(sp)
                boards.append(b)
                fams.append(f)
                groups.append(gid)       # every variant of one base board
        gid += 1                          # shares a group, hence a split
    boards = boards[:samples]
    fams, groups = fams[:samples], groups[:samples]

    X = np.zeros((len(boards), px, px, 3), dtype=np.uint8)
    y = np.zeros(len(boards), dtype=np.int64)
    specs = [spec_of(b) for b in boards]
    for i, b in enumerate(boards):
        X[i] = render(b, px)
        y[i] = b.person[0] * n + b.person[1]
    return X, y, np.array(fams), np.array(specs), np.array(groups)


SPLITS = ["train", "val", "test", "seen"]


def make_splits(groups, rng, frac=(0.80, 0.10, 0.10), seen_frac=0.05):
    """Group-level split, plus a 'seen' slice carved out of the training groups.

    train  unseen images from training groups, used for fitting
    val    unseen groups, used for early stopping / checkpoint choice
    test   unseen groups, reported once
    seen   unseen images from TRAINING groups -- the easy condition, kept only
           so the scene-level and image-level numbers can be compared
    """
    uniq = np.unique(groups)
    rng.shuffle(uniq)
    n1 = int(len(uniq) * frac[0])
    n2 = n1 + int(len(uniq) * frac[1])
    which = {g: 0 for g in uniq[:n1]}
    which.update({g: 1 for g in uniq[n1:n2]})
    which.update({g: 2 for g in uniq[n2:]})
    split = np.array([which[g] for g in groups], dtype=np.int8)
    tr = np.flatnonzero(split == 0)
    held = rng.choice(tr, size=int(len(tr) * seen_frac), replace=False)
    split[held] = 3
    return split


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--px", type=int, default=64)
    ap.add_argument("--samples", type=int, default=24000)
    ap.add_argument("--walls", type=int, default=3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default="data/sar4.npz")
    a = ap.parse_args()

    X, y, fams, specs, groups = build(a.n, a.px, a.samples, a.walls, a.seed)
    split = make_splits(groups, np.random.default_rng(a.seed + 1))
    os.makedirs(os.path.dirname(a.out) or ".", exist_ok=True)
    np.savez_compressed(a.out, X=X, y=y, family=fams, spec=specs,
                        group=groups, split=split, n=a.n, px=a.px)
    assert len(set(specs.tolist())) == len(specs), "duplicate boards survived"
    print("distinct boards: %d of %d (deduplicated)" % (len(specs), len(specs)))
    print("groups: %d;  split sizes " % len(np.unique(groups)) + "  ".join(
        "%s=%d" % (nm, int((split == i).sum())) for i, nm in enumerate(SPLITS)))
    for i, nm in enumerate(SPLITS):
        gs = set(groups[split == i].tolist())
        print("  %-6s %d images, %d groups" % (nm, int((split == i).sum()), len(gs)))
    tg = set(groups[split == 0].tolist()) | set(groups[split == 3].tolist())
    for i, nm in ((1, "val"), (2, "test")):
        overlap = tg & set(groups[split == i].tolist())
        print("  group overlap train/%s: %d %s" % (nm, len(overlap),
                                                   "OK" if not overlap else "LEAK"))

    counts = np.bincount(y, minlength=a.n * a.n)
    print("%d images %s  ->  %s" % (len(X), X.shape[1:], a.out))
    print("family mix : " + "  ".join(
        "%s=%d" % (f, int((fams == f).sum())) for f in ("robot", "person",
                                                        "walls", "all")))
    print("label counts (r,c grid):")
    for r in range(a.n):
        print("  " + "  ".join("%5d" % counts[r * a.n + c] for c in range(a.n)))
    print("min/max per cell: %d / %d" % (counts.min(), counts.max()))


if __name__ == "__main__":
    main()
