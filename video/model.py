"""R7 Final film data.  All dollar quantities are in units of D_F.

The p = K = 1 witness follows the exact scalar flow.  Array values and
conditional bounds are floating-point evaluations.  See model_notes.md.
"""
from __future__ import annotations

import math
from pathlib import Path
import runpy

import numpy as np


SOURCE = Path(__file__).resolve().parents[1] / "submission" / "v22-triple-crash-criteria"
_reference = runpy.run_path(str(SOURCE / "check_v22.py"))
EDGES = tuple(_reference["EDGES"])
Z = 0.02
DELTA = 0.0002
BP = 10_000


def triangle(reverse: bool = False, z: float = Z, samples: int = 60) -> dict:
    """Evaluate the nine transfers on a uniform paired-turnover clock.

    samples counts subintervals per leg.  Each row k*samples is the
    completed prefix of k legs.  Reverse changes only chronology.
    """
    if not math.isfinite(z) or z <= 0:
        raise ValueError("The common transfer size must be positive and finite.")
    if not isinstance(samples, (int, np.integer)) or samples < 1:
        raise ValueError("Use a positive integer number of subintervals per leg.")
    edges = EDGES[::-1] if reverse else EDGES
    n = len(edges)
    step = np.arange(n * samples + 1) / samples
    X, A, area, y = np.zeros((4, len(step), 3))
    # For a local amount h, integrate from the start of the leg.  No time
    # stepping, impulse jumps or post-hoc endpoint corrections are used.
    h = z * (np.arange(1, samples + 1)[:, None] / samples)
    for k, (seller, buyer) in enumerate(edges):
        start = k * samples
        rows = slice(start + 1, start + samples + 1)
        sign = np.zeros(3)
        sign[seller], sign[buyer] = -1, 1
        da = h * np.abs(sign)
        dx = h * sign
        X[rows] = X[start] + dx
        A[rows] = A[start] + da
        area[rows] = area[start] + (X[start] + dx / 2) * da
        y[rows] = y[start] * np.exp(-da) - sign * np.expm1(-da)
    if not np.isfinite(y).all() or np.min(y) <= -1:
        raise ValueError("The path leaves the positive price domain.")
    loss = -np.log1p(y)
    return dict(
        edges=list(edges), z=z, M=n * z, step=step, m=step * z,
        X=X, A=A, area=area, y=y, J=X-y, price=1+y, loss=loss,
        bp=BP * loss, leading_bp=(-1 if reverse else 1) * BP * z**2,
    )


def _loss_ceiling(xi: np.ndarray, y: np.ndarray, budget: float) -> float:
    """R7 remaining-budget test at full coverage.  -inf excludes closure."""
    if np.any(np.abs(xi) > budget):
        return -math.inf
    lo = np.minimum(y, 0) - budget
    hi = np.maximum(y, 0) + budget
    if np.any(lo <= -1):
        raise ValueError("The activity envelope must stay in the positive domain.")
    j = xi - y
    peak = np.maximum((xi + budget) / 2 - j, 0)
    tent = peak**2 - (np.maximum(y, 0)**2 + np.maximum(-j, 0)**2) / 2
    recovery = np.minimum.reduce([
        hi * budget, np.maximum(tent, 0), peak * (-math.expm1(-budget)),
    ])
    floor = np.maximum(lo, -j - recovery)
    if np.any(floor > hi):
        return -math.inf
    # At full coverage the minimum component also bounds the mean from below.
    return float(np.min(-np.log1p(floor)))


def distance() -> list[dict]:
    """Conditional bounds after each completed forward leg, including zero.

    Fix full coverage, delta=.0002, and nonbinding bands and caps.  lower
    displays six places rounded down as in R7.  lower_raw retains precision.
    """
    path = triangle(samples=1)
    if np.min(path["loss"][-1]) < DELTA or np.any(path["X"][-1] != 0):
        raise ValueError("The proposed suffix cannot serve as a reaching witness.")
    out = []
    for k, (xi, y) in enumerate(zip(path["X"], path["y"])):
        upper = (len(EDGES) - k) * Z
        closure = float(np.max(np.abs(xi)))
        gap = -math.expm1(-DELTA) - (xi - y)
        if not upper:
            out.append(dict(leg=k, lower=0., lower_raw=0., upper=0., resource=0.,
                            closure=0., exclusion=0., U=None, deficit=float(max(gap))))
            continue

        # D_-(s)=s here.  All three nodes must be targeted, so the sum of
        # closure costs and all eligible increments equals sum(required).
        descent = np.maximum(0, DELTA + np.log1p(np.minimum(y, 0)))
        rec = np.maximum(gap, 0) / (np.maximum(y, 0) + upper)
        required = np.maximum.reduce([np.abs(xi), 2 * descent - xi, descent + rec])
        resource = min(upper, max(closure, float(required.sum()) / 2))
        U = _loss_ceiling(xi, y, upper)
        if U < DELTA:
            raise ArithmeticError("The exclusion test conflicts with a feasible suffix.")

        # Smaller budgets fail closure first.  Above that threshold, nested
        # envelopes make the ceiling monotone.  Keep the lower endpoint.
        left, right = closure, upper
        if k == 0:
            left = 2 * math.sqrt(-math.expm1(-DELTA))
        elif _loss_ceiling(xi, y, left) < DELTA:
            for _ in range(56):
                mid = (left + right) / 2
                if _loss_ceiling(xi, y, mid) < DELTA:
                    left = mid
                else:
                    right = mid
        raw = max(resource, left)
        lower = math.floor(raw * 1_000_000) / 1_000_000
        out.append(dict(leg=k, lower=lower, lower_raw=raw, upper=upper,
                        resource=resource, closure=closure, exclusion=left,
                        U=U, deficit=float(max(gap))))
    return out


def scaling(n: int = 121) -> dict:
    """Rescale the fixed triangle on 0.0018 <= M <= 0.18, in log spacing."""
    if n < 2:
        raise ValueError("The scale sweep requires at least two endpoints.")
    sizes = np.geomspace(Z / 100, Z, n)
    forward, reverse = [
        np.stack([triangle(rev, float(z), 1)["bp"][-1] for z in sizes])
        for rev in (False, True)
    ]
    return dict(M=len(EDGES)*sizes, leading_bp=BP*sizes**2,
                forward_bp=forward, reverse_bp=reverse)


def verify() -> None:
    """Cross-check the film computations against R7 and its regression code."""
    if not __debug__:
        raise RuntimeError("Run the regressions with assertions enabled.")
    close = np.testing.assert_allclose
    for reverse, sign in [(False, 1), (True, -1)]:
        data = triangle(reverse)
        edges = data["edges"]
        # Only the unit ledgers and areas in this check use rational arithmetic.
        assert _reference["area_exact"](edges) == ([6] * 3, [sign] * 3)
        X, A, P = (data[key] for key in ("X", "A", "area"))
        close(X.sum(axis=1), 0, atol=1e-16)
        close(A.sum(axis=1), 2 * data["m"], atol=1e-16)
        close(X[-1], 0, atol=1e-16)
        close(A[-1], 6 * Z, atol=1e-16)
        close(P[-1], sign * Z**2, atol=1e-18)
        close(np.diff(P, axis=0), np.diff(A, axis=0) * (X[1:] + X[:-1]) / 2,
              rtol=0, atol=1e-18)
        assert np.all(data["price"] > 0) and np.min(sign * data["loss"][-1]) > DELTA

        # Independent RK4 implementation in the paper's supplemental checks.
        loss, recovery = _reference["run"](edges, Z, 1., 1.)
        close(data["loss"][-1], loss, rtol=0, atol=2e-14)
        close(data["J"][-1], recovery, rtol=0, atol=2e-14)
        coarse = triangle(reverse, samples=1)
        for key in ("price", "X", "A", "area", "loss"):
            close(data[key][::60], coarse[key], rtol=0, atol=1e-16)

    # The published lower bounds were printed downward.  Check all columns
    # alongside the directly evaluated thresholds in the paper's regression.
    _reference["check_r6_degeneracy_and_distance"]()
    rows = distance()
    table = [
        # prefix,  max deficit, ceiling, resource, lower, upper
        (0, 2.000e-4, .008133, .001967, .028282, .180),
        (3, 5.921e-4, .003260, .002559, .047887, .120),
        (5, 3.856e-4, .001075, .020000, .028183, .080),
        (7, 2.154e-4, .000385, .022791, .029319, .040),
        (8, 1.638e-5, .000380, .020000, .020000, .020),
        (9, -1.466e-4, None, 0., 0., 0.),
    ]
    for k, gap, ceiling, resource, lower, upper in table:
        row = rows[k]
        assert float(f"{row['deficit']:.3e}") == gap
        assert (None if row["U"] is None else round(row["U"], 6)) == ceiling
        assert round(row["resource"], 6) == resource
        assert (row["lower"], row["upper"]) == (lower, upper)
    coarse_forward = triangle(samples=1)
    for row in rows:
        assert row["closure"] <= row["lower"] <= row["lower_raw"] <= row["upper"]
        k = row["leg"]
        if row["lower"] > row["resource"]:
            assert _loss_ceiling(coarse_forward["X"][k], coarse_forward["y"][k],
                                 row["lower"]) < DELTA

    sweep = scaling()
    for name, sign in [("forward_bp", 1), ("reverse_bp", -1)]:
        ratio = sign * sweep[name] / sweep["leading_bp"][:, None]
        assert np.all(ratio > 0)
        close(ratio[0], 1, rtol=.002)
    print("PASS exact unit areas, paired ledgers, sampled flows, RK4, R7 table and scale sweep")


if __name__ == "__main__":
    verify()
