"""EP07 film example derived from the model in sections 2 and 7.

The matched-price prefixes are a new illustration, not a manuscript table.
As in model.py, one unit of paired turnover is D_F (100 cents on screen).
"""
from __future__ import annotations

import math
from functools import lru_cache


FORMULAS = {
    "contrastSetup": r"p=K=1\qquad\mathsf C_1",
    "contrastReturn": r"r=\log(2-e^{-0.60})\approx 0.37238",
    "contrastLeft": r"\mathfrak D_{\rm L}\le 9\times 2\cents=18\cents",
    "contrastRight": r"\mathfrak D_{\rm R}\ge |X_{\rm A}|>22\cents",
}

OUT = 0.60
BACK = math.log1p(-math.expm1(-OUT))
OPEN = OUT - BACK


def _prefix(z):
    """Price displacement of B and its signed ledger at turnover z.

    A's displacement is the negative of B's throughout. On the second leg
    B's price is (2 - exp(-OUT)) exp(-s) = exp(BACK - s). Consequently
    both prices return to 1 exactly, without a rounded transfer or price reset.
    """
    if z <= OUT:
        return -math.expm1(-z), z
    remaining = (OUT + BACK) - z
    return math.expm1(remaining), OPEN + remaining


def verify():
    """Audit both continuations with direct seller and buyer price updates."""
    import model

    def check(test, message):
        if not test:
            raise AssertionError(message)

    def near(a, b):
        return math.isclose(a, b, rel_tol=0, abs_tol=3e-14)

    def walk(transfers, prices=(1., 1., 1.), ledger=(0., 0., 0.)):
        p, x = list(prices), list(ledger)
        cost, floor = 0., min(p)
        for seller, buyer, z in transfers:
            check(seller != buyer and z > 0, "Invalid transfer")
            k = math.exp(-z)
            p[seller] *= k
            p[buyer] = 2 - (2 - p[buyer]) * k
            x[seller] -= z
            x[buyer] += z
            # Both scalar branches are monotone during a single transfer.
            floor = min(floor, *p)
            cost += z
            check(floor > 0 and near(sum(x), 0.), "Domain or pairing error")
        return dict(price=p, ledger=x, turnover=cost, price_floor=floor)

    check(model.DELTA == .0002 and model.Z == .02 and len(model.EDGES) == 9,
          "Different triangle or target")
    nine = [(s, b, model.Z) for s, b in model.EDGES]
    prefix = [(0, 1, OUT), (1, 0, BACK)]
    mirror = [(b, s, z) for s, b, z in prefix]
    right = walk(prefix)
    for j in range(201):
        z = (OUT + BACK) * (j / 200)
        steps = [(0, 1, min(z, OUT))]
        if z > OUT:
            steps.append((1, 0, z - OUT))
        state = walk(steps if z else [])
        dy, dx = _prefix(z)
        for i, sign in enumerate((-1, 1, 0)):
            check(near(state["price"][i], 1 + sign * dy) and
                  near(state["ledger"][i], sign * dx), "Plot differs from flow")
    check(all(near(p, 1.) for p in right["price"]) and
          near(abs(right["ledger"][0]), OPEN), "Price return or balance failed")
    restored = walk(mirror, right["price"], right["ledger"])
    check(all(near(p, 1.) for p in restored["price"]) and
          all(near(x, 0.) for x in restored["ledger"]), "Mirror failed")
    left_finish = walk(nine)
    right_finish = walk(mirror + nine, right["price"], right["ledger"])
    reference = model.triangle(samples=1)["bp"][-1]
    for final in (left_finish, right_finish):
        loss = [-model.BP * math.log(p) for p in final["price"]]
        check(min(loss) >= model.BP * model.DELTA and
              all(near(x, 0.) for x in final["ledger"]), "Target failed")
        check(max(abs(a-b) for a, b in zip(loss, reference)) < 1e-10,
              "Triangle mismatch")
        final["loss_log_bp"] = loss
    check(near(left_finish["turnover"], .18) and .18 < .22 < OPEN and
          OPEN < right_finish["turnover"], "Distance bounds not separated")
    return dict(
        provenance="New film illustration derived from paper.tex, model and distance sections.",
        assumptions="F = D_F = p = K = 1, complete triangle, C1, activity only, "
                    "optional idling, common time and deadline, ample resources.",
        target="Loss of at least 2 log bp per asset and all dollar ledgers closed.",
        units="D_F = 100 cents for amounts. Distances count future paired turnover only.",
        outward=OUT, return_amount=BACK, right_snapshot=right,
        price_identity="B after reversal = exp(log(2-exp(-0.60))-r) = 1, A = 2-B, C = 1.",
        left_suffix=left_finish, right_mirror_only=restored, right_suffix=right_finish,
        proof="Left: nine feasible transfers. Right: |X_A| cannot fall faster than "
              "paired turnover. Swapping A and B on the two transfers then doing "
              "the same nine transfers gives a finite feasible continuation.",
        left_upper=.18, right_lower=OPEN, right_upper=right_finish["turnover"],
        plot_samples_checked=201,
    )


def _ramp(u, a, b):
    return max(0., min(1., (u-a)/(b-a)))


def _amount(t):
    return OUT * _ramp(t, .20, .36) + BACK * _ramp(t, .39, .53)


@lru_cache(maxsize=1)
def _witness():
    import model
    route = ["ABC"[s] + "→" + "ABC"[b] for s, b in model.EDGES]
    return route, min(model.triangle(samples=1)["bp"][-1])


def _market(c, x, u, traded):
    from canvas import BLUE, CYAN, GOLD, GRID, HEAVY, LIGHT, MUTE, WHITE
    accent = GOLD if traded else CYAN
    colors = (BLUE, CYAN, LIGHT)
    t = min(.53, max(0., u))
    dy, dx = _prefix(_amount(t)) if traded else (0., 0.)
    if not traded:
        title = "Left    /    No trades yet"
    elif u < .20:
        title = "Right    /    Two transfers"
    elif u < .39:
        title = "Right    /    A → B     60¢"
    elif u < .53:
        title = "Right    /    B → A     ≈ 37.24¢"
    else:
        title = "Right    /    Prices restored"
    c.text(x, 239, title, 42, accent, "center", font=HEAVY, limit=780)
    x0, x1 = x-272, x+352
    for level in (.5, 1., 1.5):
        y = 382 - 158*(level-1)
        c.text(x0-30, y, f"{level:.2f}", 27, MUTE, "right")
        c.line(x0, y, x1, y, GRID, 2)
    # Equal horizontal positions represent the same elapsed time, including
    # the idle intervals. All three traces share a common vertical scale.
    xx = lambda v: x0 + (x1-x0)*v/.53
    c.line(xx(t), 293, xx(t), 471, MUTE, 1.6, .58, (4, 7))
    c.line(x0, 382, xx(t), 382, LIGHT, 4)
    if traded and t > .20:
        times = [i/400 for i in range(80, math.ceil(t*400))] + [t]
        path = [(xx(v), 158*_prefix(_amount(v))[0]) for v in times]
        for sign, color in ((1, BLUE), (-1, CYAN)):
            c.poly([(a, 382+sign*b) for a, b in path], color, 5)
            if dy > .075:
                c.bead(xx(t), 382+sign*158*dy, color, 7)
    c.bead(xx(t), 382, WHITE, 7)
    for y, label in ((511, "Asset"), (566, "Price"), (621, "Balance")):
        c.text(x-389, y, label, 32, MUTE)
    for i, sign in enumerate((-1, 1, 0)):
        a = x-100 + 196*i
        price, balance = 1 + sign*dy, 100*sign*dx
        c.text(a, 511, "ABC"[i], 33, colors[i], "center", font=HEAVY)
        c.text(a, 566, f"{price:.3f}", 38, WHITE, "center")
        amount = f"{balance:+.2f}¢" if abs(balance) >= .005 else "0¢"
        c.text(a, 621, amount, 37, accent if balance else LIGHT, "center", limit=181)
    c.line(x-389, 664, x+389, 664, GRID, 2)


def draw(c, u, eq):
    """Draw within the EP07 content area. The series renderer owns the frame."""
    from canvas import CYAN, GOLD, GRID, LIGHT, MUTE, WHITE
    left, right = 515, 1405
    c.line(960, 219, 960, 852, GRID, 2)
    _market(c, left, u, False)
    _market(c, right, u, True)
    if u < .53:
        eq(c, left, 731, "contrastSetup", 48, WHITE, limit=745, height=74)
        c.text(left, 811, "Ample time   ·   No binding caps", 35, LIGHT, "center")
    else:
        # This is a possible future route. Keep the comparison snapshots fixed.
        route, min_loss = _witness()
        p = _ramp(u, .53, .68) * len(route)
        for k, direction in enumerate(route):
            x = left + (k-4)*86
            c.text(x, 705, direction, 26, CYAN if p >= k+1 else MUTE, "center")
            c.line(x-33, 731, x+33, 731, GRID, 3)
            if p > k:
                c.line(x-33, 731, x-33+66*min(1, p-k), 731, CYAN, 4)
        c.text(left, 765, f"Feasible route   ·   Minimum loss {min_loss:.2f} log bp",
               31, LIGHT, "center", a=_ramp(u, .54, .59), limit=770)
        eq(c, left, 828, "contrastLeft", 49, CYAN, _ramp(u, .613, .68),
           limit=755, height=66)
    if u < .32:
        c.text(right, 731, "Target   ·   At least 2 log bp lost per asset", 35, WHITE,
               "center", limit=774)
        c.text(right, 811, "All dollar balances must close", 35, LIGHT, "center")
    elif u < .565:
        eq(c, right, 731, "contrastReturn", 43, WHITE, limit=755, height=74)
        c.text(right, 811, "Reverse just enough to restore prices", 35, LIGHT, "center")
    elif u < .72:
        c.text(right, 731, "All three prices are back at 1", 37, WHITE, "center")
        c.text(right, 811, "Two balances remain open", 35, GOLD, "center")
    else:
        c.text(right, 705, f"A needs about {100*OPEN:.2f}¢ in net purchases", 34,
               LIGHT, "center", limit=765)
        c.text(right, 765, "Each cent of turnover can close at most 1¢ on A", 31,
               LIGHT, "center", limit=765)
        eq(c, right, 828, "contrastRight", 49, GOLD, _ramp(u, .75, .815),
           limit=755, height=66)
