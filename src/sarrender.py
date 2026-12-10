#!/usr/bin/env python3
"""
sarrender.py -- fast raster renderer for SearchAndRescue boards.

This is the renderer used to build the CNN's dataset. It draws the same sprites
as sarviz.py -- PDDLGym's floor and wall tiles, our own person / robot /
hospital pictograms -- so a training image is pixel-for-pixel the kind of thing
panel A of the paper figure shows. It is pure PIL rather than matplotlib because
the dataset needs tens of thousands of images: ~1 ms each here against ~50 ms
through a matplotlib figure.

    from sarrender import Board, render
    img = render(Board(n=4, walls=[(0,1)], robot=(2,3), hospital=(3,3),
                       person=(3,1)), px=64)     # -> HxWx3 uint8
"""
import os
from collections import namedtuple

import numpy as np
from PIL import Image

Board = namedtuple("Board", "n walls robot hospital person")

ASSETS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")
GRIDLINE = (201, 201, 196)

_CACHE = {}


def tile(name, size):
    """Sprite as RGBA at `size` px, cached."""
    key = (name, size)
    if key not in _CACHE:
        im = Image.open(os.path.join(ASSETS, "sar_%s.png" % name)).convert("RGBA")
        _CACHE[key] = im.resize((size, size), Image.LANCZOS)
    return _CACHE[key]


def render(board, px=64, gridlines=True):
    """Board -> (px, px, 3) uint8. Cell size is px // n, so pick px a multiple."""
    n = board.n
    cell = px // n
    side = cell * n
    canvas = Image.new("RGBA", (side, side), (255, 255, 255, 255))

    def paste(name, rc, inset=0):
        if rc is None:
            return
        r, c = rc
        s = cell - 2 * inset
        if s <= 0:
            return
        canvas.alpha_composite(tile(name, s), (c * cell + inset, r * cell + inset))

    walls = set(board.walls)
    for r in range(n):
        for c in range(n):
            if (r, c) not in walls:
                paste("clear", (r, c))
    for w in walls:
        paste("wall", w)
    # hospital, then person over it, then robot -- the robot never shares a cell
    # with the person in generated data, so their order is immaterial
    paste("hospital", board.hospital, inset=max(1, cell // 16))
    paste("person", board.person, inset=max(1, cell // 10))
    paste("robot", board.robot, inset=max(1, cell // 10))

    arr = np.asarray(canvas.convert("RGB")).copy()
    if gridlines and cell >= 8:
        for k in range(1, n):
            arr[k * cell, :, :] = GRIDLINE
            arr[:, k * cell, :] = GRIDLINE
    return arr


def to_png(board, path, px=256):
    Image.fromarray(render(board, px)).save(path)


if __name__ == "__main__":
    b = Board(n=4, walls=[(0, 1), (2, 1), (2, 2)], robot=(2, 3),
              hospital=(3, 3), person=(3, 1))
    to_png(b, "render_check.png", px=256)
    print(render(b, 64).shape, "wrote render_check.png")
