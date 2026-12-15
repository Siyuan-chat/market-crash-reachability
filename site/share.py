"""Render the site's 1200 × 630 social card from the checked model trajectories.

Windows, Python 3.11, NumPy 2.4.6, SciPy 1.17.1, Pillow 13.0.0 and the
system Segoe UI + Consolas fonts. Run 'python -B site/share.py' from the
checkout. Pages serves the committed PNG, so deployment needs no fonts.
"""
import hashlib
import json
import os
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFont

from experiments import VIDEO, trajectories

SIZE = (1200, 630)
DPI_SCALE = 4
BG, TEXT, SOFT = "#080e12", "#f1f5f5", "#aabdc8"
MINT, GOLD, GRID = "#65e5c3", "#ffc16c", "#293b45"
FONTS = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"


def point(x, y):
    return round(DPI_SCALE * x), round(DPI_SCALE * y)


def dashed(points, dash=14, gap=9):
    """Split a polyline into visible runs by arc length in display pixels."""
    xy = np.asarray(points)
    arc = np.r_[0., np.cumsum(np.linalg.norm(np.diff(xy, axis=0), axis=1))]
    for start in np.arange(0., arc[-1], dash + gap):
        stop = min(start + dash, arc[-1])
        ends = np.array([np.interp((start, stop), arc, axis) for axis in xy.T]).T
        interior = xy[(arc > start) & (arc < stop)]
        yield np.vstack((ends[0], interior, ends[1]))


def render():
    report = json.loads((VIDEO / "verification.json").read_text("utf-8"))
    pair = trajectories(report)["overlap"]["20"]
    curves = [[100 * (price - 1) for price in side[1]] for side in pair]
    if max(abs(value) for series in curves for value in series) > 20:
        raise ValueError("Asset B no longer fits the plotted return range")
    canvas = Image.new("RGB", point(*SIZE), BG)
    draw = ImageDraw.Draw(canvas)

    def label(x, y, text, size, color=TEXT, face="seguisb", anchor="ls"):
        font = ImageFont.truetype(str(FONTS / (face + ".ttf")), size * DPI_SCALE,
                                  layout_engine=ImageFont.Layout.BASIC)
        draw.text(point(x, y), text, font=font, fill=color, anchor=anchor)

    def dot(x, y, radius, color):
        draw.ellipse((point(x - radius, y - radius), point(x + radius, y + radius)), color)

    def stroke(points, color, width=1, broken=False):
        for run in dashed(points) if broken else [points]:
            draw.line([point(*p) for p in run], color, round(width * DPI_SCALE), joint="curve")

    # The same paired arrows as site/mark.svg, in its 36-unit view box.
    for color, coords in [(MINT, [(4, 16), (11, 9), (31, 9), (24, 3), (31, 9), (24, 15)]),
                          (GOLD, [(32, 20), (25, 27), (5, 27), (12, 33), (5, 27), (12, 21)])]:
        icon = [(59 + 1.24 * x, 54 + 1.24 * y) for x, y in coords]
        stroke(icon, color, 4)
        for x, y in icon:
            dot(x, y, 2, color)
    label(123, 84, "FINAL MANUSCRIPT", 23, MINT, "consola")
    label(1140, 84, "16 December 2026", 23, SOFT, "consola", "rs")
    stroke([(60, 121), (1140, 121)], GRID, 1.5)

    label(57, 238, "When Can", 74)
    label(55, 321, "Markets Crash", 74)
    label(57, 404, "Without News?", 74, MINT)
    label(60, 507, "Siyuan Ye", 34)
    label(60, 546, "Independent Researcher", 23, SOFT, "segoeui")

    label(640, 183, "Asset B · Simple return", 24)
    label(1140, 183, "9 × 20¢ · Overlapping", 22, SOFT, "segoeui", "rs")
    left, right, middle, half_height = 711, 1134, 328, 108
    for i in range(5):
        x = left + i * (right - left) / 4
        stroke([(x, middle - half_height), (x, middle + half_height)], GRID)
    for tick in (20, 0, -20):
        y = middle - tick * half_height / 20
        stroke([(left, y), (right, y)], GRID if tick else "#5b727e", 1.5)
        label(left - 13, y + 6, f"{tick}%".replace("-", "−"), 20, SOFT, "consola", "rs")
    label(left, 471, "0%", 19, SOFT, "consola")
    label((left + right) / 2, 471, "Normalized execution time", 19, SOFT, "segoeui", "ms")
    label(right, 471, "100%", 19, SOFT, "consola", "rs")

    for series, name, color, broken, x in zip(curves, ("Forward", "Reverse"),
                                              (MINT, GOLD), (False, True), (642, 907)):
        points = [(left + (right - left) * i / (len(series) - 1), middle - r * half_height / 20)
                  for i, r in enumerate(series)]
        stroke(points, color, width=4.5, broken=broken)
        dot(*points[-1], 6, color)
        stroke([(x, 530), (x + 43, 530)], color, width=4.5, broken=broken)
        label(x + 54, 538, name, 22)
        label(x + 233, 538, f"{series[-1]:+.2f}%".replace("-", "−"), 24, color, "consolab", "rs")
    return canvas.resize(SIZE, Image.Resampling.LANCZOS)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Model checks require assertions enabled.")
    output = Path(__file__).with_name("share.png")
    render().save(output, format="PNG", compress_level=9)
    print(hashlib.sha256(output.read_bytes()).hexdigest(), output.name)
