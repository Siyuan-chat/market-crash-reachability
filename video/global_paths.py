"""Ten-asset samples for V22-R7 Final, normalized prices S/F in calendar time.

Use halving(), severe(q) or rolling(). Each row in prices corresponds to t.
The radial trials are numerical reconstructions. The rolling illustration
samples the separate interval-checked construction from the appendix.
"""

from functools import lru_cache
from pathlib import Path
import json
import math

import numpy as np


def _summary(t, prices, k, turnover, targets, ledger, sales, evidence):
    losses = -np.log(prices[-1])
    mean = float(losses.mean())
    coverage = float(sorted(losses, reverse=True)[targets - 1])
    return dict(
        t=t.tolist(), prices=prices.tolist(), T=float(t[-1]), K=k, M=turnover,
        p=0, terminal=prices[-1].tolist(), alpha=targets / 10,
        crisis=min(mean, coverage), mean_loss=mean, coverage_loss=coverage,
        G=math.exp(-mean), ledger=ledger.tolist(), ledger_max=float(abs(ledger).max()),
        sales=None if sales is None else sales.tolist(),
        max_sales=None if sales is None else float(sales.max()), evidence=evidence,
    )


def _grid(order):
    # Integrate in phase z, u = sin²(pi*z/2). Clustering at both ends
    # resolves a small direction component near the end of a ramp.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    phase = np.r_[0., (nodes + 1.) / 2., 1.]
    u = np.sin(phase * (np.pi / 2)) ** 2
    du = np.r_[0., weights * (np.pi / 4) * np.sin(np.pi * phase[1:-1]), 0.]
    return phase, u, du


def _radial(q, order):
    """Solve the nine/ten dimensional cut and direction equations."""
    half = q is None
    n, rho, T, h, gross = (10, .4, 40., .2, 30.) if half else (9, 1., 4., .012, 500.)
    phase, u, weights = _grid(order)
    nodes, w = np.polynomial.legendre.leggauss(order)
    z = phase[:, None] * ((nodes + 1.) / 2.)
    v = np.sin(z * (np.pi / 2)) ** 2
    kernel = (rho * h * np.exp(-rho * h * (u[:, None] - v)) *
              phase[:, None] * np.pi / 4 * w * np.sin(np.pi * z))
    uniform = np.full(10, .1)
    terminal = uniform if half else np.r_[[q*q] * 9, 1 - 9*q*q]
    # Alternating ramps and constant stages, with both endpoints smoothed.
    @lru_cache(maxsize=4)
    def geometry(b):
        low = b if half else .001
        stages = np.full((n, 10), low**2)
        stages[:, -1] = b*b
        np.fill_diagonal(stages, 1 - (n-1)*low**2 - (not half)*b*b)
        boundaries = np.vstack((uniform, stages.repeat(2, axis=0), terminal))
        left, right = boundaries[:-1, None, :], boundaries[1:, None, :]
        directions = np.sqrt((1-u[:, None])*left + u[:, None]*right)
        # Variation of constants. Only three distinct source functions
        # occur on the ramps, since permutations leave sum(sqrt(Y)) fixed.
        pulses = []
        for j in [0, 2, -1]:
            source = np.sqrt((1-v[..., None])*left[j] + v[..., None]*right[j]).sum(axis=-1)
            pulses.append((source * kernel).sum(axis=-1))
        forcing = np.empty((2*n + 1, len(u)))
        forcing[0], forcing[2:-1:2], forcing[-1] = pulses
        return directions, forcing, boundaries

    def evaluate(params, draw=False):
        b = params[0]
        edges = np.r_[h/2, params[1:], T-h/2]
        dt = np.full(2*n+1, h)
        dt[1::2] = np.diff(edges) - h
        if dt.min() <= 0 or not 0 < b < .25:
            raise ArithmeticError("Infeasible stage lengths or direction")
        direction, forcing_base, boundaries = geometry(b)
        decay = np.exp(-rho * dt[:, None] * u)
        forcing = forcing_base.copy()
        forcing[1::2] = direction[1, 0].sum() * (1 - decay[1::2])
        r = math.sqrt(10)
        for j in range(len(dt)):
            forcing[j] += r * decay[j]
            r = forcing[j, -1]
        x = direction * forcing[..., None]
        dw = (dt[:, None] * weights)[..., None]
        ledger = .5*(x[-1, -1]**2 - 1) + rho*(dw*x*(x-1)).sum(axis=(0, 1))
        if not draw:
            residual = x[-1, -1, 0] - .5 if half else ledger[-1]
            return np.r_[residual, np.diff(ledger[:n])]

        # Integrate (a0-u_i)/(2*x_i), using u_i/x_i = x'_i + rho*(x_i-1).
        # The paper explicitly omits the q=1e-8 quadrature.
        sales = None if q == 1e-8 else (
            (dw*(gross/x - rho*(x-1))).sum(axis=(0, 1)) + 1 - x[-1, -1]) / 2
        t = np.r_[0., np.cumsum(dt)[:-1]][:, None] + dt[:, None]*u
        t = np.r_[t[:, :-1].ravel(), T]
        prices = np.vstack((x[:, :-1].reshape(-1, 10), x[-1, -1]))
        path = _summary(t, prices, rho/gross, 5*gross*T, n, ledger, sales,
                        "Floating-point reconstruction")
        slope = np.diff(boundaries, axis=0) / dt[:, None]
        net = (.5*forcing[..., None]**2 * slope[:, None] +
               rho*x*(direction*direction.sum(axis=-1, keepdims=True)-1))
        path.update(q=q, b=float(b), cuts=params[1:].tolist(), h=h, rho=rho,
                    a0=gross, sampled_net_max=float(abs(net).max()), execution="C0")
        return path

    # Start Newton at equal-weight cuts for the unsmoothed direction.
    b = .06 if half else .015
    low = b if half else .001
    a = math.sqrt(1 - (n-1)*low**2 - (not half)*b**2)
    H = a + (n-1)*low + (not half)*b
    t = np.linspace(0, T, 4097)
    r = H + (math.sqrt(10) - H) * np.exp(-rho*t)
    weight = (a-low)*r*((a+low)*r-1)
    integral = np.r_[0, np.cumsum(weight[1:] + weight[:-1])]
    x = np.r_[b, np.interp(np.arange(1, n)/n, integral/integral[-1], t)]
    for _ in range(20):
        error = evaluate(x)
        if abs(error).max() < 2e-12:
            return evaluate(x, draw=True)
        jac = np.column_stack([(evaluate(x+d)-evaluate(x-d))/2e-6 for d in 1e-6*np.eye(n)])
        x -= np.linalg.solve(jac, error)
    raise ArithmeticError("Radial solve failed to converge")


def halving():
    """Fig03 trial, a common terminal price of approximately one half."""
    return _radial(None, 64)


def severe(q=1e-2):
    """Fig04 family, assets 0..8 are targets and asset 9 compensates."""
    if q not in (1e-2, 1e-4, 1e-8):
        raise ValueError("Expected one of the three published trial directions")
    return _radial(q, 64)


def _buy(s):
    r = math.sqrt(3)
    return -.25*np.log(1.5 - 2*(s-.5)**2) + np.arctanh((2*s-1)/r)/(2*r)


def _sell(s):
    return .25*np.log(.5 + 2*(s-.5)**2) + .5*np.arctan(2*s-1)


def _flow(start, signed):
    """Invert the two monotone primitives of the K=2 dollar clock."""
    func = _buy if signed[-1] > 0 else _sell
    target = func(start) + signed
    lo, hi = np.full_like(signed, .5), np.full_like(signed, 1.34)
    if target.min() < func(.5) or target.max() > func(1.34):
        raise ArithmeticError("Price outside primitive bracket")
    for _ in range(54):
        mid = (lo+hi)/2
        left = func(mid) < target
        lo, hi = np.where(left, mid, lo), np.where(left, hi, mid)
    return (lo+hi)/2


def rolling():
    """Fig05 interval witness. Two samples at t=20 represent the band reset.

    Prices 0..4 are targets, 5..9 compensators. The displayed path uses
    the midpoint of the published bracket. Bounds apply to the exact root.
    """
    c = .760653684943585
    lows = [1.085409, 1.087707, 1.085158, 1.099042,
            1.106127, 1.122661, 1.14, 1.15, .75]
    targets, comps = np.arange(5), np.arange(5, 10)
    prices = [np.ones((1, 10))]
    ledger, sales = np.zeros(10), np.zeros(10)
    amounts, endpoints = [], []
    # Each leg has constant dollar rate. Sample in dollars before
    # converting to calendar time and include every turning point.
    def leg(buyer, seller, dollars=None, floor=None):
        opening = prices[-1][-1]
        if floor is not None:
            dollars = float(_sell(opening[seller[0]]) - _sell(floor))
        if dollars <= 0:
            raise ArithmeticError("Nonpositive transfer")
        z = np.linspace(0, dollars, 49)[1:]
        sample = np.tile(opening, (len(z), 1))
        sample[:, buyer] = _flow(opening[buyer[0]], z)[:, None]
        sample[:, seller] = _flow(opening[seller[0]], -z)[:, None]
        if floor is not None:
            sample[-1, seller] = floor
        # The integral of P_-'(s)/s is atan(2*s-1).
        sales[seller] += (np.arctan(2*opening[seller]-1) -
                          np.arctan(2*sample[-1, seller]-1))
        ledger[buyer] += dollars
        ledger[seller] -= dollars
        prices.append(sample)
        amounts.append(dollars)
        endpoints.append(sample[-1].tolist())

    for low in lows:
        leg(targets, comps, floor=c)
        leg(comps, targets, floor=low)
    close = prices[-1][-1]
    leg(comps, targets, floor=9/16)
    for j in range(5):
        leg([5+(j+1) % 5], [5+j], dollars=.04)

    a1, a2 = math.fsum(amounts[:18]), amounts[18]
    rates = [a1/20]*18 + [(a2+.2)/20]*6
    times = [0.]
    for i, (amount, rate) in enumerate(zip(amounts, rates)):
        times.extend(np.linspace(times[-1], times[-1] + amount/rate, len(prices[i+1])+1)[1:])
        if i == 17:
            times[-1] = 20.
            times.append(20.)
    times[-1] = 40.
    prices.insert(19, close[None, :])
    base = np.ones((len(times), 10))
    base[times.index(20.)+1:] = close
    path = _summary(np.asarray(times), np.vstack(prices), 2., 5*(a1+a2)+.2, 5,
                    ledger, sales, "Floating-point replay of the interval-checked schedule")
    path.update(
        lower=(.75*base).tolist(), upper=(1.25*base).tolist(), execution="C1",
        close=close.tolist(), rate_max=max(rates[0]/.75, rates[-1]/.5625),
        day1_amount=a1, day2_amount=a2, amounts=amounts, endpoints=endpoints,
        root_bracket=[.76065368494358, .76065368494359],
        certified_bounds=json.loads((Path(__file__).parent/"support"/"rolling_limits.json").read_text()),
    )
    return path


def _check_interval(path):
    """Run the cited rational checker, sending its JSON to memory only."""
    import io
    import json
    import runpy
    from contextlib import nullcontext
    from fractions import Fraction
    from pathlib import Path

    src = Path(__file__).resolve().parents[1] / "research/v19-activity-recovery"
    stream = io.StringIO()

    def output(filename, mode, encoding):
        if (filename, mode, encoding) != (
                "research/v19-activity-recovery/independent_c1_certificate.json",
                "w", "utf-8"):
            raise ValueError("Unexpected checker output")
        return nullcontext(stream)

    module = runpy.run_path(str(src / "verify_c1_independent_rational.py"),
                            init_globals={"open": output})
    if not module["verify"]():
        raise ArithmeticError("Rational certificate failed")
    cert = json.loads(stream.getvalue())

    def compare(value, interval):
        left, right = map(Fraction, interval)
        assert float(left)-1e-13 <= value <= float(right)+1e-13

    compare(path["M"], cert["total_amount"])
    compare(path["day1_amount"], cert["day1_amount"])
    compare(path["day2_amount"], cert["day2_amount"])
    for j, leg in enumerate(path["endpoints"][:19]):
        compare(path["amounts"][j], cert["edge_amounts"][j])
        compare(leg[0], cert["target_prices_at_endpoints"][j+1])
        compare(leg[5], cert["compensator_prices_at_endpoints"][j+1])
    for j, price in enumerate(path["terminal"][5:]):
        compare(price, cert["compensator_final_prices"][j])
    print("PASS floating replay against rational event enclosures (1e-13 plotting tolerance)")
    return cert


def _check(interval=False):
    if not __debug__:
        raise RuntimeError("Run without -O for numerical checks")
    for q, loss, sales in [(None, math.log(2), 6724.54), (.01, 4.08329, 698769.15),
                           (.0001, 8.22846, 703402.95), (1e-8, 16.51777, None)]:
        path = halving() if q is None else severe(q)
        finer = _radial(q, 96)
        assert abs(path["crisis"] - loss) < 5e-6
        assert path["ledger_max"] < 1e-9 and path["sampled_net_max"] < path["a0"]
        assert np.min(path["prices"]) > 0 and np.min(np.diff(path["t"])) > 0
        assert max(abs(np.subtract(finer["terminal"], path["terminal"]))) < 1e-10
        if sales is None:
            assert path["max_sales"] is None
        else:
            assert abs(path["max_sales"] - sales) < .005
            assert abs(path["max_sales"] - finer["max_sales"]) < 1e-4
        print("PASS radial", q, "loss", path["crisis"], "sales", path["max_sales"],
              "residual", path["ledger_max"])
    path = rolling()
    prices = np.asarray(path["prices"])
    assert np.all(prices >= path["lower"]) and np.all(prices <= path["upper"])
    assert path["t"].count(20.) == 2 and np.min(np.diff(path["t"])) == 0
    assert path["close"][:5] == [.75]*5 and path["terminal"][:5] == [.5625]*5
    assert path["ledger_max"] < 1e-12 and path["M"] < 11.261627
    assert path["rate_max"] < .133 and path["G"] < .84 and path["max_sales"] < 2
    print("PASS rolling", "M", path["M"], "G", path["G"], "residual", path["ledger_max"])
    if interval:
        _check_interval(path)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-interval", action="store_true")
    _check(parser.parse_args().check_interval)
