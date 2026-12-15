#!/usr/bin/env python3
r"""Build the six vector illustrations beside this script.

Run from the revision directory with python figures/draw_figures.py.
Requirements: Python 3.10+, NumPy, SciPy and pdflatex on PATH (standalone,
TikZ, amsmath and Latin Modern). Each resulting PDF is a separate source
figure. The script uses only the constants below and the manuscript formulas.

Construction I and II use the numerical trials, with affine ramps in Y,
a DOP853 solve on each smooth piece and a simultaneous root solve for b
and the end times of the internal ramps. The two-session plots evaluate the
price primitives at the center of the certified root bracket. The rigorous
interval calculation is separate from the plotting calculation.
"""

import shutil
import subprocess
from uuid import uuid4
from pathlib import Path
from math import sqrt, log, atan, atanh
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root

# Endpoint times of successive rising ramps (starting estimates only).
START_I = [.055, .95, 2.1, 4.05, 7.55, 12.52, 17.96, 23.48, 29., 34.52]
START_II = [.010, .092, .185, .294, .425, .589, .807, 1.125, 1.696]


def radial(z, record=False, q=1e-4):
    """Solve the radial ODE and dollar ledgers on the individual linear Y ramps."""
    n = len(z)
    T, h, k, gross = (40., .2, .4, 30.) if n == 10 else (4., .012, 1., 500.)
    b = z[0]
    ends = np.r_[h, z[1:]]
    low = np.full(10, b if n == 10 else .001)
    low[-1] = b
    Y = np.tile(low**2, (n, 1))
    Y[np.arange(n), np.arange(n)] += 1 - Y[0].sum()
    first = np.full(10, .1)
    last = first if n == 10 else np.r_[np.full(9, q*q), 1-9*q*q]
    knots = np.r_[0., np.column_stack((ends, np.r_[ends[1:]-h, T-h])).ravel(), T]
    knots_y = np.vstack([first, np.repeat(Y, 2, axis=0), last])
    assert (np.diff(knots) > 0).all() and (knots_y > 0).all()
    state = np.r_[sqrt(10), np.zeros(20 if record else 10)]
    times, paths = [], []
    max_net = 0
    for i, dt in enumerate(np.diff(knots)):
        y0, y1 = knots_y[i:i+2]
        slope = (y1-y0)/dt

        def flow(t, state):
            nonlocal max_net
            r = state[0]
            y = (1-t/dt)*y0 + (t/dt)*y1
            v = np.sqrt(y)
            x = r*v
            dr = k*(v.sum()-r)
            cost = k*x*(x-1)
            if record:
                u = .5*r*r*slope + k*r*(v.sum()*y-v)
                max_net = max(max_net, np.abs(u).max())
                return np.concatenate(([dr], cost, (gross-u)/(2*x)))
            return np.concatenate(([dr], cost))

        sol = solve_ivp(flow, (0, dt), state, method="DOP853", rtol=3e-12,
                        atol=3e-14, dense_output=record)
        if not sol.success:
            raise ArithmeticError(sol.message)
        state = sol.y[:, -1]
        if record:
            a = np.sin(np.linspace(0, np.pi/2, 65))**2
            a = np.r_[0, 1e-7, 1e-6, 1e-5, 1e-4, a[1:-1], 1-1e-4, 1-1e-5, 1-1e-6, 1-1e-7, 1]
            times.extend(knots[i] + dt*a)
            y = (1-a[:,None])*y0 + a[:,None]*y1
            paths.extend(sol.sol(dt*a)[0, :, None] * np.sqrt(y))
    ledger = (state[0]**2 * last - 1)/2 + state[1:11]
    if record:
        return (np.array(times), np.array(paths), ledger, np.max(state[11:]), max_net)
    return np.r_[state[0]/sqrt(10)-.5, ledger[:-1]] if n == 10 else ledger[:-1]


def trials():
    for guess, q in ((START_I, None), (START_II, 1e-2), (START_II, 1e-4)):
        result = root(lambda z: radial(z, q=q), guess, tol=5e-11)
        if not result.success:
            raise ArithmeticError(result.message)
        t,x,ledger,sales,max_net = radial(result.x, True, q=q)
        assert np.all(x > 0) and np.abs(ledger).max() < 1e-8
        if len(guess) == 10:
            assert max_net < 30 and abs(sales-6724.54) < .005
            assert np.max(np.abs(x[-1]-.5)) < 1e-9
        elif q == 1e-2:
            assert max_net < 500 and abs(sales-698769.15) < .005
            assert abs(-np.log(x[-1]).mean()-4.08329) < 5e-6
        else:
            assert max_net < 500 and abs(sales-703402.95) < .005
            assert abs(-np.log(x[-1]).mean()-8.22846) < 5e-6
            assert abs(x[-1,0]-1e-4*np.linalg.norm(x[-1])) < 1e-12
        print(f"{'I' if len(guess) == 10 else 'II'}   q={q}   "
              f"mean log loss={-np.log(x[-1]).mean():.8f}   "
              f"b={result.x[0]:.10f}   max |X|={np.abs(ledger).max():.3g}   "
              f"max sales={sales:.6f}")
        if q != 1e-2:
            yield t, x


def primitive(x, direction):
    z = 2*x-1
    if direction == 1:
        return -.25*log((3-z*z)/2) + atanh(z/sqrt(3))/(2*sqrt(3))
    return .25*log((1+z*z)/2) + .5*atan(z)


def advance(x, amount, direction):
    dest = primitive(x, direction) + direction*amount
    return brentq(lambda u: primitive(u, direction)-dest, .5, 1.34, xtol=1e-15)


def sessions():
    """Five parallel pairs followed by five sequential compensator transfers."""
    c = .760653684943585  # midpoint of the certified two-session root bracket
    lows = [1.085409, 1.087707, 1.085158, 1.099042, 1.106127,
            1.122661, 1.14, 1.15, .75, 9/16]
    x = y = 1.
    steps = []
    for j, low in enumerate(lows):
        if j < 9:
            dz = primitive(y, -1) - primitive(c, -1)
            steps.append((x, y, dz, 1))
            x, y = advance(x, dz, 1), c
        dz = primitive(x, -1) - primitive(low, -1)
        steps.append((x, y, dz, -1))
        x, y = low, advance(y, dz, 1)
    assert abs(sum(s*z for _, _, z, s in steps)) < 1e-11
    A1 = sum(z for _, _, z, _ in steps[:18])
    A2 = steps[-1][2]
    d1, d2 = A1/20, (A2+.2)/20
    assert 5*(A1+A2)+.2 < 11.261627
    assert max(d1/.75, d2/(9/16)) < .133
    # The gross share rate uses only the active assets. Keep its segments
    # separate at discontinuities, including the start of the final cycle.
    time = 0.
    result = []
    for j, (x0, y0, amount, s) in enumerate(steps):
        rate = d1 if j < 18 else d2
        stage = []
        for z in np.linspace(0, amount, 49):
            a, b = advance(x0, z, s), advance(y0, z, -s)
            stage.append([time+z/rate, a, *([b]*5), rate/min(a,b)])
        time += amount/rate
        result.append(np.array(stage))
    assert abs(result[17][-1,0]-20) < 1e-12
    assert abs(result[17][-1,1]-.75) < 1e-12
    assert abs(result[18][-1,1]-9/16) < 1e-12
    yy = np.full(5, y)
    for i in range(5):
        j = (i+1)%5
        stage = []
        for z in np.linspace(0, .04, 21):
            p = yy.copy()
            p[i] = advance(yy[i], z, -1)
            p[j] = advance(yy[j], z, 1)
            stage.append([time+z/d2, x, *p, d2/min(p[i],p[j])])
        yy = p
        time += .04/d2
        result.append(np.array(stage))
    end = np.array([x]*5+list(yy))
    G = np.prod(end)**.1
    assert np.all((1.2 < yy) & (yy < 1.23)) and G < .84
    assert abs(time-40) < 1e-12
    print(f"Two-session C1   M={5*(A1+A2)+.2:.8f}   G={G:.8f}   "
          f"rate={max(d1/.75,d2/(9/16)):.8f}")
    return result

FILES = [
    "Fig01_trade_activity_not_conservation",
    "Fig02_powerlaw_log_response",
    "Fig03_I_ten_asset_float_paths",
    "Fig04_II_nine_target_float_paths",
    "Fig05_III_C1_two_session_prices",
    "Fig06_III_C1_max_gross_share_rate",
]

PREAMBLE = r"""
\documentclass[11pt,tikz,border=0pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath}
\usetikzlibrary{arrows.meta}
\pdfinfoomitdate=1
\pdftrailerid{}
\pdfsuppressptexinfo=15
\definecolor{ink}{HTML}{273641}
\definecolor{navy}{HTML}{254F68}
\definecolor{rust}{HTML}{974F38}
\definecolor{pine}{HTML}{397369}
\definecolor{gridline}{HTML}{DCE3E6}
\definecolor{muted}{HTML}{596B74}
\tikzset{base/.style={draw=muted,line width=.42pt},
  grid/.style={draw=gridline,line width=.34pt},
  ref/.style={draw=muted,line width=.56pt,dash pattern=on 2pt off 2pt},
  curve/.style={line width=1.08pt,line cap=round,line join=round},
  alt/.style={dash pattern=on 4.1pt off 2.5pt},
  fine/.style={dash pattern=on 1.1pt off 1.7pt},
  tick/.style={font=\footnotesize}, labeltext/.style={font=\small}}
\begin{document}
\begin{tikzpicture}[x=1mm,y=1mm,text=ink,every node/.style={inner sep=0pt}]
"""
END = r"\end{tikzpicture}" + "\n" + r"\end{document}"


def diagram():
    return r"""
\path[use as bounding box] (0,0) rectangle (148,43);
\foreach \x/\symbol/\name in {21/i/Seller,127/j/Buyer}{
  \draw[navy,fill=navy!4,line width=.8pt] (\x,34) circle (4.5);
  \node at (\x,34) {$\symbol$};
  \node[labeltext] at (\x,26) {\name};
}
\draw[navy,line width=.94pt,-{Stealth[length=2.6mm,width=1.9mm]}]
   (27,34) -- (121,34);
\node[text=navy] at (74,38.2) {Paired dollar transfer $\mathrm{d}z_e$};
\node[labeltext] at (21,19.7) {$\mathrm{d}X_i = -\mathrm{d}z_e$};
\node[labeltext] at (127,19.7) {$\mathrm{d}X_j = \mathrm{d}z_e$};
\node[labeltext] at (74,19.7) {$\mathrm{d}X_i+\mathrm{d}X_j = 0$};
\node[labeltext,text=pine] at (21,13.8) {$\mathrm{d}A_i = \mathrm{d}z_e$};
\node[labeltext,text=pine] at (127,13.8) {$\mathrm{d}A_j = \mathrm{d}z_e$};
\node[labeltext,text=pine] at (74,13.8) {$\mathrm{d}A_i+\mathrm{d}A_j = 2\,\mathrm{d}z_e$};
\draw[grid] (3,9.4) -- (145,9.4);
\node at (74,4.4) {$\mathrm{d}\mathcal E = -\kappa\,[R(S_i)+R(S_j)]\,\mathrm{d}z_e$};
"""


def simplify(p, tolerance=.012):
    """Drop nearly collinear vertices in physical drawing units (mm)."""
    if len(p) <= 2:
        return p
    dx, dy = p[-1]-p[0]
    x, y = (p-p[0]).T
    err = np.abs(dx*y-dy*x) / np.hypot(dx, dy)
    i = err.argmax()
    if err[i] <= tolerance:
        return p[[0,-1]]
    return np.vstack([simplify(p[:i+1])[:-1], simplify(p[i:])])


class Plot:
    """Physical dimensions are mm, assuming 0.96 of a 154 mm line width."""

    def __init__(self, title, xlabel, ylabel, xlim, ylim, xticks, yticks,
                 left=17, top=61):
        self.left = left
        self.right = 143
        self.bottom = 15
        self.top = top
        self.xlim, self.ylim = xlim, ylim
        self.lines = [rf"\path[use as bounding box] (0,0) rectangle (148,{top+12});"]
        self.text(74, top+7, title)
        self.text((left+143)/2, 3.2, xlabel, "labeltext")
        self.text(3.5, (15+top)/2, ylabel, "labeltext,rotate=90")
        for x in xticks:
            a = self.X(x)
            self.line(a, 15, a, 13.8, "base")
            self.text(a, 10.4, f"{x:g}", "tick")
        for y, label in yticks:
            a = self.Y(y)
            if a > 15.01:
                self.line(left, a, 143, a, "grid")
            self.line(left-1.2, a, left, a, "base")
            self.text(left-2.4, a, label, "tick,anchor=east")
        self.line(left, top, left, 15, "base")
        self.line(left, 15, 143, 15, "base")

    def X(self, x):
        a, b = self.xlim
        return self.left+(self.right-self.left)*(x-a)/(b-a)

    def Y(self, y):
        a, b = self.ylim
        return self.bottom+(self.top-self.bottom)*(y-a)/(b-a)

    def text(self, x, y, words, style=""):
        self.lines.append(rf"\node[{style}] at ({x:.4f},{y:.4f}) {{{words}}};")

    def line(self, a, b, c, d, style):
        self.lines.append(rf"\draw[{style}] ({a:.4f},{b:.4f}) -- ({c:.4f},{d:.4f});")

    def trace(self, t, x, style):
        p = simplify(np.column_stack((self.X(t), self.Y(x))))
        coords = " -- ".join(f"({a:.4f},{b:.4f})" for a,b in p)
        self.lines.append(rf"\draw[curve,{style}] {coords};")

    def mark(self, t, x, color):
        self.lines.append(rf"\fill[{color}] ({self.X(t):.4f},{self.Y(x):.4f}) circle (1.45pt);")

    def label(self, x, y, words, style):
        self.line(x, y, x+9, y, "curve,"+style)
        self.text(x+11, y, words, "labeltext,anchor=west")

    def tex(self):
        return "\n".join(self.lines)


def ticks(a):
    return [(v, f"{v:g}") for v in a]


def response():
    p = Plot("Power-law sensitivity of log prices",
             r"Normalized price $x=S/F$", r"Log-price response $x^{p-2}$",
             (.46, 1.7), (0,5), np.arange(.6,1.7,.2), ticks(range(6)))
    p.line(p.X(1), 15, p.X(1), p.top, "ref")
    x = np.linspace(.46, 1.7, 401)
    for j, style in enumerate(("navy", "rust,alt", "pine,fine")):
        p.trace(x, x**(j-2), style)
        p.label(109, 54-6*j, rf"$p={j}$", style)
    p.mark(1,1,"ink")
    return p.tex()


# Draw x_1 last: several low paths coincide after the high position passes on.
LEAD_PATH = "navy,line width=1.2pt"
OTHER_PATHS = "navy!55!white,line width=.63pt"


def halving(t,x):
    p = Plot("Construction I. Ten-asset halving trajectory",
             r"Auxiliary time $t$", r"Normalized price $x_i$",
             (0,40), (0,3.3), range(0,41,5), ticks(np.arange(0,3.1,.5)))
    level = "rust,alt,line width=.82pt"
    p.line(p.left,p.Y(.5),143,p.Y(.5),level)
    for j in range(1,10):
        p.trace(t,x[:,j],OTHER_PATHS)
    p.trace(t,x[:,0],LEAD_PATH)
    p.mark(40,.5,"rust")
    p.label(90, p.Y(2.75), r"Asset 1 ($x_1$)", LEAD_PATH)
    p.label(90, p.Y(2.25), "Assets 2--10", OTHER_PATHS)
    p.label(90, p.Y(1.75), r"Terminal level $1/2$", level)
    return p.tex()


def nine(t,x):
    p = Plot(r"Construction II. Nine targets with $q=10^{-4}$",
             r"Auxiliary time $t$", r"Normalized price $x_i$ (log scale)",
             (0,4), (-4.25,.8), np.arange(0,4.1,.5),
             [(j, rf"$10^{{{j}}}$") for j in range(-4,1)], left=21)
    for j in range(1,9):
        p.trace(t,np.log10(x[:,j]),OTHER_PATHS)
    p.trace(t,np.log10(x[:,0]),LEAD_PATH)
    p.trace(t,np.log10(x[:,9]),"rust,alt")
    p.mark(4,np.log10(x[-1,0]),"navy")
    p.mark(4,np.log10(x[-1,9]),"rust")
    # Keep the 10^{-1} gridline out of the legend's middle row.
    p.lines.append(r"\fill[white] (88,43) rectangle (132,47);")
    p.label(90, 50.2, r"Target 1 ($x_1$)", LEAD_PATH)
    p.label(90, 45.2, "Targets 2--9", OTHER_PATHS)
    p.label(90, 40.2, r"Compensator ($x_{10}$)", "rust,alt")
    return p.tex()


def prices(steps):
    p = Plot(r"Interval-verified two-session prices in $\mathsf C_1$",
             r"Physical time $t$", r"Normalized price",
             (0,40), (.5,1.34), range(0,41,5),
             ticks([.6,.8,1,1.2]), top=65)
    p.line(p.X(20),15,p.X(20),p.top,"ref")
    for level in (.75, 9/16):
        p.line(p.left,p.Y(level),143,p.Y(level),"ref")
    data = np.vstack(steps)
    p.trace(data[:,0],data[:,1],"navy")
    common = np.vstack(steps[:19])
    p.trace(common[:,0],common[:,2],"rust,alt")
    cycle = np.vstack(steps[19:])
    for j in range(2,7):
        p.trace(cycle[:,0],cycle[:,j],"rust,alt,line width=.87pt")
    p.mark(20,.75,"navy")
    p.mark(40,9/16,"navy")
    p.text(p.X(20)+2,p.Y(.75)+2.5,"$3/4$","tick,anchor=west")
    p.text(141,p.Y(9/16)+4.6,"$9/16$","tick,anchor=east")
    p.label(91,p.Y(1.07),"Five targets","navy")
    p.label(91,p.Y(.96),"Five compensators","rust,alt")
    return p.tex()


def rates(steps):
    p = Plot(r"Derived $\mathsf{C}_1$ gross share rate schedule",
             r"Physical time $t$", r"Maximum gross share rate",
             (0,40), (0,.15), range(0,41,5),
             [(0, "0")]+[(a, f"{a:.2f}") for a in np.arange(.02,.13,.02)],
             left=18)
    p.line(p.X(20),15,p.X(20),p.top,"ref")
    p.line(p.left,p.Y(.133),143,p.Y(.133),"rust,alt,line width=.85pt")
    p.text(141,p.Y(.133)+2.8,r"Upper bound $0.133$","tick,anchor=east,text=rust")
    for step in steps:
        p.trace(step[:,0],step[:,-1],"navy")
    return p.tex()


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so numerical checks are enabled.")
    here = Path(__file__).resolve().parent
    engine = shutil.which("pdflatex")
    if not engine:
        local = here.parent.parent.parent / ".tooling/tinytex/TinyTeX/bin/windows"
        engine = shutil.which("pdflatex", path=str(local))
    if not engine:
        raise RuntimeError("pdflatex is required on PATH.")
    first, second = trials()
    steps = sessions()
    figures = [diagram(), response(), halving(*first), nine(*second),
               prices(steps), rates(steps)]
    folder = here / ("typeset-" + uuid4().hex)
    folder.mkdir()
    try:
        for name, body in zip(FILES, figures, strict=True):
            tex = folder / (name+".tex")
            tex.write_text(PREAMBLE + body + "\n" + END, encoding="ascii")
            out = subprocess.run(
                [engine, "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", tex.name], cwd=folder, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            if out.returncode:
                raise RuntimeError(out.stdout[-1500:].decode("utf-8", "replace"))
            print("Built", name)
        for name in FILES:
            (folder / (name+".pdf")).replace(here / (name+".pdf"))
    finally:
        for suffix in (".log", ".aux", ".tex", ".pdf"):
            for name in FILES:
                (folder / (name+suffix)).unlink(missing_ok=True)
        folder.rmdir()


if __name__ == "__main__":
    main()
