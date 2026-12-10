#!/usr/bin/env python3
"""
sarviz.py -- publication figures for the SearchAndRescue conformant-planning
example.

Five panels, each a standalone PDF so they can be placed independently in LaTeX,
plus a combined preview:

  A  scene      what the network sees: the rendered grid, sprites only
  B  prior      the network's distribution over the person's location
  C  posterior  the same distribution after :constraints removes the wall cells
  D  plan       Probabilistic-FF's plan over the conditioned belief
  E  plan       P-CPCES's plan, same instance, same threshold

D and E share a colour scale and a caption format so the two planners can be
compared directly: the difference that matters is how many cells each one
blindly attempts a pickup in.

The floor tile, wall and hospital are PDDLGym's own SearchAndRescue assets; the
person and robot are flat pictograms (assets/), for legibility at print
size and in greyscale.

    python3 sarviz.py --problem grid4.pddl \\
                      --belief runs/g4_constraints/sar_problem.pddl \\
                      --plan   runs/g4_constraints/pff.log \\
                      --outdir fig
"""
import argparse, os, re, sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Rectangle, FancyArrowPatch, Circle

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checkplan import read_plan, simulate                      # one source of truth

# ---------------------------------------------------------------- palette
# Single-hue sequential ramp, light -> dark, for magnitude (the belief).
SEQ = ["#cde2fb", "#b7d3f6", "#9ec5f4", "#86b6ef", "#6da7ec", "#5598e7",
       "#3987e5", "#2a78d6", "#256abf", "#1c5cab", "#184f95", "#104281",
       "#0d366b"]
CMAP = LinearSegmentedColormap.from_list("nesy_seq", SEQ)

INK      = "#1a1a18"   # primary text
MUTED    = "#6b6b66"   # secondary text
GRIDLINE = "#c9c9c4"
SURFACE  = "#ffffff"
WALLFILL = "#e8e7e3"   # neutral, so excluded cells read as "not part of the ramp"
PATH     = "#b8532b"   # the plan, deliberately off the sequential hue
ASSETS   = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")


# ---------------------------------------------------------------- parsing
def rc(cell):
    m = re.match(r"f(\d+)-(\d+)f", cell)
    return int(m.group(1)), int(m.group(2))


def read_board(path):
    """Grid size, walls, robot, hospital and the person's true cell."""
    txt = open(path).read()
    cells = set(re.findall(r"f\d+-\d+f", txt))
    n = max(max(rc(c)) for c in cells) + 1
    def one(pred):
        m = re.search(r"\(%s \S+ (f\d+-\d+f)\)" % pred, txt)
        return rc(m.group(1)) if m else None
    walls = [rc(c) for c in re.findall(r"\(wall-at \S+ (f\d+-\d+f)\)", txt)]
    return n, walls, one("robot-at"), one("hospital-at"), one("person-at")


def read_belief(path):
    """cpt lines -> prior; the positive wall-exclusion `or` clause -> posterior."""
    txt = open(path).read()
    prior = {rc(c): float(v) for c, v in
             re.findall(r"\(cpt \(person-at person0 ([^\s)]+)\) ([0-9.]+)\)", txt)}
    m = re.search(r"\(or ((?:\(person-at person0 [^\s)]+\)\s*)+)\)", txt)
    post = None
    if m:
        keep = {rc(c) for c in
                re.findall(r"\(person-at person0 ([^\s)]+)\)", m.group(1))}
        z = sum(v for k, v in prior.items() if k in keep)
        post = {k: v / z for k, v in prior.items() if k in keep}
    tau = float(re.search(r"\(:goal ([0-9.]+)", txt).group(1))
    return prior, post, tau


# ---------------------------------------------------------------- drawing
_SPRITES = {}
def sprite(name):
    if name not in _SPRITES:
        _SPRITES[name] = plt.imread(os.path.join(ASSETS, "sar_%s.png" % name))
    return _SPRITES[name]


LABEL_BAND = 0.26          # bottom strip of every cell, reserved for the value
SPRITE_MID = 0.58          # centre of the sprite band, in cell units


def place(ax, name, r, c, n, pad=0.10, z=5, alpha=1.0, band=False):
    """Draw a sprite inside cell (r, c), preserving its aspect ratio.

    band=True keeps it clear of the bottom label strip, so a probability can be
    printed under it without collision."""
    img = sprite(name)
    h, w = img.shape[0], img.shape[1]
    side = (1.0 - LABEL_BAND if band else 1.0) - 2 * pad
    if w >= h:
        dw, dh = side, side * h / w
    else:
        dh, dw = side, side * w / h
    x0 = c + 0.5 - dw / 2
    yc = (n - 1 - r) + (SPRITE_MID if band else 0.5)
    y0 = yc - dh / 2
    ax.imshow(img, extent=(x0, x0 + dw, y0, y0 + dh), zorder=z,
              interpolation="antialiased", alpha=alpha)


def new_board(n, title=None, scale=1.05):
    fig, ax = plt.subplots(figsize=(n * scale, n * scale + (0.42 if title else 0)))
    ax.set_xlim(-0.02, n + 0.02)
    ax.set_ylim(-0.02, n + 0.02)
    ax.set_aspect("equal")
    ax.axis("off")
    if title:
        ax.set_title(title, color=INK, fontsize=11, pad=8, loc="left")
    fig.patch.set_facecolor(SURFACE)
    return fig, ax


def cells(ax, n, walls, values=None, label=False, vmax=None):
    """Grid background. `values` maps (r,c) -> probability for the heatmap."""
    vmax = vmax or (max(values.values()) if values else 1.0)
    for r in range(n):
        for c in range(n):
            y = n - 1 - r
            if (r, c) in walls:
                fc, tc, txt = WALLFILL, MUTED, None
            elif values is None:
                fc, tc, txt = SURFACE, INK, None
            else:
                v = values.get((r, c), 0.0)
                fc = CMAP(0.06 + 0.94 * (v / vmax) ** 0.65)
                # ink on light fills, surface on dark ones -- text never wears
                # the ramp colour itself
                tc = SURFACE if (v / vmax) > 0.55 else INK
                txt = ("%.3f" % v).lstrip("0") if v >= 0.0005 else None
            ax.add_patch(Rectangle((c, y), 1, 1, facecolor=fc,
                                   edgecolor=GRIDLINE, linewidth=0.8, zorder=1))
            if label and (r, c) in walls:
                ax.text(c + 0.5, y + LABEL_BAND / 2, "0", ha="center",
                        va="center", fontsize=8.5, color=MUTED, zorder=7)
            elif label and txt:
                ax.text(c + 0.5, y + LABEL_BAND / 2, txt, ha="center",
                        va="center", fontsize=8.5, color=tc, zorder=7)


def furniture(ax, n, walls, robot, hospital, person=None, faded=False,
              band=False, floor=None):
    """floor: grid size n to also draw the `clear` tile in every non-wall cell,
    so the heatmap panels show the same terrain as the scene."""
    a = 0.42 if faded else 1.0
    if floor:
        for r in range(floor):
            for c in range(floor):
                if (r, c) not in walls:
                    # the floor tile is light, so on the heatmap panels it is
                    # kept very faint: it should read as terrain, not lighten
                    # the cell and flatten the probability ramp
                    place(ax, "clear", r, c, floor, pad=0.03 if band else 0.0,
                          z=2, alpha=0.20 if faded else a, band=band)
    for (r, c) in walls:
        place(ax, "wall", r, c, n, pad=0.0 if not band else 0.03, z=3,
              alpha=a, band=band)
    if hospital:
        place(ax, "hospital", *hospital, n=n, z=4, alpha=a, band=band,
              pad=0.06 if not band else 0.10)
    if robot:
        place(ax, "robot", *robot, n=n, z=6, alpha=a, band=band)
    if person:
        place(ax, "person", *person, n=n, z=6, band=band)


# ---------------------------------------------------------------- panels
def panel_scene(n, walls, robot, hospital, person, out):
    """The image the network sees: PDDLGym's floor tile everywhere, walls over
    it, and the robot / person / hospital on top."""
    fig, ax = new_board(n)
    cells(ax, n, walls=[])                       # plain grid; tiles supply colour
    for r in range(n):
        for c in range(n):
            if (r, c) not in walls:
                place(ax, "clear", r, c, n, pad=0.0, z=2)
    furniture(ax, n, walls, robot, hospital, person)
    # cell boundaries go back on top -- the full-bleed tiles cover the grid
    # drawn underneath them, and the grid is what makes the board readable
    for r in range(n):
        for c in range(n):
            ax.add_patch(Rectangle((c, n - 1 - r), 1, 1, fill=False,
                                   edgecolor=GRIDLINE, linewidth=0.9, zorder=8))
    save(fig, out)


def panel_belief(n, walls, robot, hospital, person, p, out, mark_truth=True,
                 wallcells=None):
    fig, ax = new_board(n)
    cells(ax, n, wallcells if wallcells is not None else [], values=p, label=True)
    furniture(ax, n, walls, robot, hospital, faded=True, band=True, floor=n)
    if mark_truth and person:
        r, c = person
        ax.add_patch(Rectangle((c + .04, n - 1 - r + .04), .92, .92, fill=False,
                               edgecolor=PATH, linewidth=1.6, linestyle=(0, (3, 2)),
                               zorder=7))
    save(fig, out)


def panel_noplan(n, walls, robot, hospital, p, tau, out, label, cap):
    """The planner returned nothing within the cap. Still worth a panel."""
    fig, ax = new_board(n)
    cells(ax, n, walls, values=p, label=True)
    furniture(ax, n, walls, robot, hospital, faded=True, band=True, floor=n)
    ax.text(0.5, -0.03, label, transform=ax.transAxes, ha="center", va="top",
            fontsize=10.5, color=INK, fontweight="bold")
    ax.text(0.5, -0.115, "no plan within %d s\n\u03c4 = %.2f" % (cap, tau),
            transform=ax.transAxes, ha="center", va="top", fontsize=9.5,
            color=MUTED, linespacing=1.5)
    save(fig, out)


def panel_plan(n, walls, robot, hospital, p, plan, tau, mass, out, label=None):
    fig, ax = new_board(n)
    cells(ax, n, walls, values=p, label=True)
    furniture(ax, n, walls, None, hospital, faded=True, band=True, floor=n)

    # walk the plan, collecting the robot's route and where it gambles
    pos = robot
    route = [pos]
    picks, drops = [], []
    for act in plan:
        op = act[0].upper()
        if op == "MOVE-ROBOT":
            pos = rc(act[3].lower())
            route.append(pos)
        elif op == "PICKUP-PERSON":
            picks.append(pos)
        elif op == "DROPOFF-PERSON":
            drops.append(pos)

    def xy(cell):
        r, c = cell
        return c + 0.5, (n - 1 - r) + SPRITE_MID

    for a, b in zip(route, route[1:]):
        x0, y0 = xy(a); x1, y1 = xy(b)
        ax.add_patch(FancyArrowPatch((x0, y0), (x1, y1), zorder=8,
                                     arrowstyle="-|>", mutation_scale=10,
                                     linewidth=1.6, color=PATH,
                                     shrinkA=13, shrinkB=13,
                                     connectionstyle="arc3,rad=0.20"))

    # numbered badges: the order in which the robot blindly tries a pickup.
    # This is the conformant hedge made visible.
    for i, cell in enumerate(picks, 1):
        x, y = xy(cell)
        ax.add_patch(Circle((x - 0.30, y + 0.24), 0.135, facecolor=PATH,
                            edgecolor=SURFACE, linewidth=1.4, zorder=11))
        ax.text(x - 0.30, y + 0.24, str(i), ha="center", va="center",
                fontsize=7.5, color=SURFACE, zorder=12, fontweight="bold")
    for cell in drops:
        x, y = xy(cell)
        ax.add_patch(Circle((x, y), 0.33, fill=False, edgecolor=PATH,
                            linewidth=1.8, linestyle=(0, (2.5, 1.8)), zorder=9))
    place(ax, "robot", *route[0], n=n, z=10, band=True)

    # two lines, so the caption never runs wider than the board it belongs to
    stats = ("%d steps  \u00b7  %d blind pickup attempt%s\nP(goal) = %.3f "
             "\u2265 \u03c4 = %.2f"
             % (len(plan), len(picks), "" if len(picks) == 1 else "s", mass, tau))
    if label:
        ax.text(0.5, -0.03, label, transform=ax.transAxes, ha="center",
                va="top", fontsize=10.5, color=INK, fontweight="bold")
    ax.text(0.5, -0.115, stats, transform=ax.transAxes, ha="center", va="top",
            fontsize=9.5, color=INK, linespacing=1.5)
    save(fig, out)


def save(fig, out, tight=True):
    kw = {"bbox_inches": "tight"} if tight else {}
    fig.savefig(out + ".pdf", facecolor=SURFACE, **kw)
    fig.savefig(out + ".png", dpi=220, facecolor=SURFACE, **kw)
    plt.close(fig)
    print("wrote %s.pdf / .png" % out)


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem", required=True, help="PDDLGym-format SAR instance")
    ap.add_argument("--belief", help="converted sar_problem.pddl (cpt + constraints)")
    ap.add_argument("--plan", help="first planner's log (panel D)")
    ap.add_argument("--plan-label", default="Probabilistic-FF")
    ap.add_argument("--plan2", help="second planner's log (panel E)")
    ap.add_argument("--plan2-label", default="P-CPCES")
    ap.add_argument("--scored-belief",
                    help="problem file whose cpt lines are the belief the "
                         "planners actually saw (the pre-conditioned one). "
                         "Defaults to --belief.")
    ap.add_argument("--outdir", default="fig")
    ap.add_argument("--cap", type=int, default=60,
                    help="the per-planner timeout used, for the caption")
    a = ap.parse_args()

    n, walls, robot, hospital, person = read_board(a.problem)
    os.makedirs(a.outdir, exist_ok=True)
    o = lambda s: os.path.join(a.outdir, s)

    panel_scene(n, walls, robot, hospital, person, o("A_scene"))

    if not a.belief:
        return
    prior, post, tau = read_belief(a.belief)
    panel_belief(n, walls, robot, hospital, person, prior, o("B_prior"),
                 wallcells=[])
    if post is not None:
        panel_belief(n, walls, robot, hospital, person, post, o("C_posterior"),
                     wallcells=walls)

    if not a.plan:
        return
    # The planners were given the already-conditioned belief, so the plans are
    # scored against that, not against the raw network output.
    scored = post if post is not None else prior
    if a.scored_belief:
        sprior, spost, stau = read_belief(a.scored_belief)
        scored, tau = (spost if spost is not None else sprior), stau

    def cellname(t):
        return "f%d-%df" % t

    for log, label, name in ((a.plan, a.plan_label, "D_plan_pff"),
                             (a.plan2, a.plan2_label, "E_plan_pcpces")):
        if not log:
            continue
        # a timed-out run leaves no log at all, and a run that finished without
        # a plan leaves one with no plan in it -- both mean "nothing to draw"
        has = os.path.exists(log) and (
            "found legal plan" in open(log).read()
            or "find a valid plan" in open(log).read())
        if not has:
            panel_noplan(n, walls, robot, hospital, scored, tau, o(name),
                         label, a.cap)
            continue
        plan = read_plan(log)
        mass = sum(v for k, v in scored.items()
                   if simulate(plan, cellname(k), cellname(robot),
                               cellname(hospital)))
        panel_plan(n, walls, robot, hospital, scored, plan, tau, mass,
                   o(name), label=label)


if __name__ == "__main__":
    main()
