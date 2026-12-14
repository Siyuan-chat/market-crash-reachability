"""Replay one matched pair in the analytical construction, V22-R7 lines 2089–2133.

The amount clock counts each transfer once. A positive signed amount buys x
and sells y. This path is distinct from the nine-excursion interval example.
"""

import json
import math

import numpy as np

from global_paths import _buy, _flow, _sell


def solve():
    """Sample all legs, including both closes, with one shared point per turn."""
    h = 1.1
    B0 = float(_buy(h) - _buy(1.0))
    D1 = float(_sell(h) - _sell(3 / 4))
    D2 = float(_sell(3 / 4) - _sell(9 / 16))
    Dstar = D1 + D2

    def cycle(e):
        b = float(_buy(h + e) - _buy(h))
        d = float(_sell(h + e) - _sell(h))
        return b, d, b - d

    lo, hi = 0.0, 0.01
    L = math.ceil((Dstar - B0) / cycle(hi)[2])
    for _ in range(54):
        mid = (lo + hi) / 2
        if L * cycle(mid)[2] < Dstar - B0:
            lo = mid
        else:
            hi = mid
    eps = min((lo, hi), key=lambda e: abs(B0 + L * cycle(e)[2] - Dstar))
    b, d, J = cycle(eps)
    amounts = [B0] + [b, -d] * L + [-D1, -D2]
    M = math.fsum(map(abs, amounts))

    # For x each exact turn is prescribed. Only y must be propagated through
    # all turns. Check scalar inversion before using a prescribed endpoint.
    levels = [h] + [h + eps, h] * L + [3 / 4, 9 / 16]
    steps = 48
    ends = list(range(0, steps * len(amounts) + 1, steps))
    x, y, X, z = np.empty((4, ends[-1] + 1))
    x[0] = y[0] = 1.0
    X[0] = z[0] = 0.0
    for j, amount in enumerate(amounts):
        start, stop = ends[j:j + 2]
        leg = slice(start + 1, stop + 1)
        signed = np.linspace(0.0, amount, steps + 1)[1:]
        x[leg] = _flow(x[start], signed)
        y[leg] = _flow(y[start], -signed)
        X[leg] = X[start] + signed
        z[leg] = z[start] + np.abs(signed)
        if abs(x[stop] - levels[j]) > 1e-13:
            raise ArithmeticError("Target inversion missed a prescribed turn")
        x[stop] = levels[j]

    split = ends[-2]
    t = np.empty_like(z)
    t[:split + 1] = 20 * (z[:split + 1] / z[split])
    t[split:] = 20 + 20 * ((z[split:] - z[split]) / (z[-1] - z[split]))
    return dict(B0=B0, b=b, d=d, J=J, D1=D1, D2=D2, Dstar=Dstar,
                L=L, eps=eps, M=M, x=x, y=y, X=X, z=z, t=t, ends=ends)


def check():
    """Verify flows by quadrature of the ODE, independent of the primitives."""
    p = solve()
    x, y, X, z, t = (p[k] for k in ("x", "y", "X", "z", "t"))
    ends = p["ends"]
    split = ends[-2]
    L = p["L"]

    def require(ok, label):
        if not ok:
            raise ArithmeticError(label)

    require(len(ends) == 2 * L + 4 and ends[0] == 0 and ends[-1] == len(t) - 1
            and np.min(np.diff(ends)) >= 24, "Incorrect turn indexing")
    require((x[0], y[0], X[0], z[0], t[0]) == (1, 1, 0, 0, 0), "Initial state")
    require(t[split] == 20 and t[-1] == 40 and np.all(np.diff(t) > 0), "Clock")
    dz, dt = np.diff(z), np.diff(t)
    direction = np.repeat([1] + [1, -1] * L + [-1, -1], np.diff(ends))
    require(np.all(dz > 0) and np.allclose(np.diff(X), direction * dz,
                                         rtol=0, atol=2e-15), "Paired transfers")
    rates = np.where(t[:-1] < 20, (p["M"] - p["D2"]) / 20, p["D2"] / 20)
    require(np.max(np.abs(dz - rates * dt)) < 1e-14, "Session speed")
    require(abs(z[-1] - p["M"]) < 1e-12 and z[-1] < 4, "Turnover")

    # Integrate dz/ds = s / (sign - 2s(s-1)) on each sample interval.
    # The same integral divided by s gives gross shares on the sell legs.
    nodes, weights = np.polynomial.legendre.leggauss(10)
    sales, ledgers, errors = [], [], []
    for prices, side in ((x, direction), (y, -direction)):
        require(np.all(np.diff(prices) * side > 0), "Nonmonotone leg")
        for day in (prices[:split + 1], prices[split:]):
            require(day.min() >= 0.75 * day[0] and day.max() <= 1.25 * day[0],
                    "Rolling band violated")
        ds = np.diff(prices)[:, None]
        s = prices[:-1, None] + ds * ((nodes + 1) / 2)
        shares = ds * (weights / 2) / (side[:, None] - 2 * s * (s - 1))
        amounts = (shares * s).sum(axis=1)
        errors.append(float(np.max(np.abs(amounts - dz))))
        sales.append(float(shares[side < 0].sum()))
        ledgers.append(float(math.fsum(side * amounts)))
    require(max(errors) < 1e-13 and max(map(abs, ledgers)) < 1e-11
            and abs(X[-1]) < 1e-12, "Model or ledger residual")
    rate_max = float(np.max(rates / np.minimum.reduce((x[:-1], x[1:], y[:-1], y[1:]))))
    require(max(sales) < 4 and rate_max < 4 / 15, "Share budget")
    require(0 < p["eps"] <= 0.01 and np.all(x[ends[1:-2:2]] == 1.1)
            and np.all(x[ends[2:-2:2]] == 1.1 + p["eps"]), "Target cycles")
    require(y[ends[1:-2:2]].min() >= 5 / 6 and y[:ends[-3] + 1].min() >= 4 / 5,
            "Compensator cycle bounds")
    require(x[split] == 3 / 4 and 1.1 < y[split] < 1.25 and x[-1] == 9 / 16
            and y[split] < y[-1] < (1 + math.sqrt(3)) / 2, "Closing prices")
    require(x[-1] * y[-1] < 99 / 128, "Pair loss bound")
    return dict(**{k: p[k] for k in ("B0", "b", "d", "J", "D1", "D2", "Dstar",
                                      "L", "eps", "M")},
                legs=len(ends) - 1, samples=len(t), split=split,
                close1=[float(x[split]), float(y[split])],
                close2=[float(x[-1]), float(y[-1])],
                X1=float(X[split]), X2=float(X[-1]), ledgers=ledgers,
                sales=sales, rate_max=rate_max, max_flow_error=max(errors),
                G=math.sqrt(x[-1] * y[-1]))


if __name__ == "__main__":
    print(json.dumps(check(), allow_nan=False))
