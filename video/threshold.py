"""Share-sale lower bounds in Theorem 4.1, in units F = eta = 1."""
from math import exp, expm1, log
from canvas import BG, HEAVY, SANS, clamp

FORMULAS = {
    "thresholdBound": r"H_i^-\ \geq\ \int_{e^{-\delta}}^1 s^{-p}\,\mathrm{d}s",
    "thresholdPrice": r"x=e^{-\delta},\qquad g_p(s)=s^p",
    "thresholdFinite": r"\int_0^1 s^{-p}\,\mathrm{d}s=\frac{1}{1-p}",
    "thresholdLog": r"\int_x^1 \frac{\mathrm{d}s}{s}=\log(1/x)=\delta",
    "thresholdFast": r"p>1:\quad\frac{e^{(p-1)\delta}-1}{p-1}",
    "thresholdIff": r"0\leq p<1",
}

MINT, GOLD, BLUE = "#64E9C6", "#FFC16E", "#8ABBFF"
WHITE, LIGHT, DIM, RULE = "#F3F7FA", "#CEDBE1", "#9FB4BE", "#2E4246"


def _ramp(t, a, b):
    v = clamp((t - a) / (b - a))
    return v * v * (3 - 2 * v)


def _bound(p, delta):
    """Integral of s**(-p) from exp(-delta) to 1, not a simulated sale."""
    return delta if p == 1 else expm1((p - 1) * delta) / (p - 1)


def _label(c, x, y, s, size, col, a=1, align="center", strong=False, limit=None):
    c.text(x, y, s, size, col, align, HEAVY if strong else SANS, a=a, limit=limit)


def _plot(c, u):
    # All three curves share linear axes. The blue arrow exits at exactly I = 8.
    px = lambda d: 159 + 132 * d
    py = lambda v: 730 - 51 * v
    end = 2 * log(5)
    finite = _ramp(u, .255, .313)
    critical = _ramp(u, .552, .608)
    fast = _ramp(u, .705, .77)
    final = _ramp(u, .818, .866)
    delta = 6 * _ramp(u, -.05, .54)
    _label(c, 113, 253, "Lower bound on shares sold", 39, WHITE, align="left", strong=True)
    _label(c, 909, 255, "Target price  x" if u < .54 else "At δ = 6,  x ≈", 31, DIM, align="right")
    _label(c, 1078, 252, f"{exp(-delta):.4f}", 39, LIGHT, align="right", strong=True)

    for n in range(0, 9, 2):
        c.line(px(0), py(n), px(6), py(n), DIM if n == 0 else RULE, 1.7, .77)
        _label(c, 132, py(n), str(n), 29, DIM, align="right")
    for n in range(7):
        c.line(px(n), py(0), px(n), py(8), DIM if n == 0 else RULE, 1.5, .65)
        _label(c, px(n), 766, str(n), 29, DIM)
    _label(c, px(3), 821, "Target log loss  δ", 34, LIGHT)
    c.line(px(0), py(2), px(6), py(2), MINT, 2, finite * .68, (8, 9))
    _label(c, px(.5), py(2) - 31, "Limit  2", 30, MINT, finite)
    guide = .7 * (1 - _ramp(u, .48, .54))
    c.line(px(delta), py(0), px(delta), py(8), LIGHT, 2, guide, (4, 9))

    def curve(p, d, color, width, a, marker):
        if d <= 0 or a <= 0:
            return
        n = max(2, round(d * 40))
        points = [(px(d * i/n), py(_bound(p, d * i/n))) for i in range(n + 1)]
        c.poly(points, color, width, a)
        if marker > 0:
            c.bead(*points[-1], color, 8, a * marker)

    # The initial price cursor sweeps all bounds together. Retrace the critical
    # and supercritical bounds in colour as the narration reaches each case.
    curve(1.5, min(end, delta), BLUE, 4, .62 - .36 * finite, 0)
    curve(1, delta, GOLD, 5, .76 - .45 * finite, 0)
    curve(.5, delta, MINT, 6, 1 - .37 * critical + .28 * final, 1 - .57 * critical + .4 * final)
    d1 = 6 * _ramp(u, .566, .732)
    d2 = end * _ramp(u, .706, .833)
    curve(1, d1, GOLD, 7, 1, 1)
    curve(1.5, d2, BLUE, 5, 1, 1 - _ramp(u, .805, .833))
    c.arrow(px(end - .07), py(_bound(1.5, end - .07)), px(end), py(8), BLUE,
            5, _ramp(u, .82, .84), tip=18)
    _label(c, 976, py(_bound(.5, 6)), "p = 0.5", 37, MINT, _ramp(u, .235, .286), "left", True)
    _label(c, 976, py(6), "p = 1", 44, GOLD, .58 * _ramp(u, .28, .34) + .42 * critical, "left", True)
    blue_label = .64 * _ramp(u, .16, .22) + .36 * fast
    c.rect(610, 314, 141, 51, BG, blue_label)
    _label(c, 619, 337, "p = 1.5", 36, BLUE, blue_label, "left", True)


def draw(c, u, eq, compact=False):
    """Draw inside x=100..1820, y=215..855. Caller supplies all film chrome."""
    u = clamp(u)
    _plot(c, u)
    center = 1482
    c.line(1155, 235, 1155, 833, RULE, 2)

    def say(y, words, size=36, col=LIGHT, strong=False):
        _label(c, center, y, words, size, col, alpha, strong=strong, limit=636)

    # Separate fades keep the two sets of LaTeX plates disjoint at a cut.
    if u < .84:
        alpha = 1 - _ramp(u, .817, .84)
        say(258, "Per asset     /     F = η = 1", 32, DIM)
        eq(c, center, 363, "thresholdBound", 54, WHITE, alpha)
        c.line(1205, 458, 1760, 458, RULE, 2, alpha)
    if u < .28:
        alpha = 1 - _ramp(u, .256, .28)
        say(523, "Price impact per share", 43, WHITE, True)
        eq(c, center, 619, "thresholdPrice", 45, LIGHT, alpha)
        say(724, "For p > 0, each share moves")
        say(776, "the price less as it falls.")
    elif u < .58:
        alpha = _ramp(u, .28, .302) * (1 - _ramp(u, .555, .58))
        say(524, "0 ≤ p < 1", 53, MINT, True)
        eq(c, center, 631, "thresholdFinite", 47, MINT, alpha)
        say(738, "The lower bound stays finite.", 37, WHITE)
        if not compact:
            say(796, "A separate construction proves feasibility.", 33, DIM)
    elif u < .84:
        alpha = _ramp(u, .58, .602) * (1 - _ramp(u, .817, .84))
        say(517, "p = 1", 57, GOLD, True)
        eq(c, center, 614, "thresholdLog", 44, GOLD, alpha)
        say(709, "Each halving adds log 2 to the bound.", 35, WHITE)
        alpha *= _ramp(u, .706, .74)
        if compact:
            say(786, "Above 1, it grows even faster.", 34, BLUE)
        else:
            eq(c, center, 789, "thresholdFast", 38, BLUE, alpha)
    else:
        alpha = _ramp(u, .84, .862)
        say(267, "Arbitrarily deep losses", 47, WHITE, True)
        say(352, "At least 9 of 10 assets", 53, MINT, True)
        say(423, "Complete network   ·   Closed dollar ledgers", 31, DIM)
        c.line(1205, 476, 1760, 476, RULE, 2, alpha)
        say(540, "Possible exactly when", 37)
        eq(c, center, 626, "thresholdIff", 68, MINT, alpha)
        say(729, "For some fixed recovery strength K", 34, WHITE)
        say(788, "and fixed finite trading limits", 34, WHITE)
