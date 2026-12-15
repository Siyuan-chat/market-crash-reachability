"""Static defaults and model data for the four research-page experiments."""
import json
import math
import sys
from pathlib import Path

import numpy as np

VIDEO = Path(__file__).resolve().parents[1] / "video"
sys.path.insert(0, str(VIDEO))
from flow_curves import overlap
from model import BP, DELTA, EDGES, Z, distance, triangle

BLOB = "https://github.com/Siyuan-chat/market-crash-reachability/blob/"
ASSETS = "ABC"
AMOUNTS = (20, 2)
METHODS = ("overlap", "sequential")
CURVE_COUNT = len(METHODS) * len(AMOUNTS) * 2 * len(ASSETS)


def trajectories(report):
    tests = report["math"]["derivations"]["continuous_orders"]["tests"]
    data = {m: {} for m in METHODS}
    for method in METHODS:
        for cents in AMOUNTS:
            pair = []
            z = cents / 100
            for rev in (False, True):
                if method == "overlap":
                    run = overlap(rev, z)
                    end = next(t for t in tests if t["z"] == z and t["reverse"] == rev)
                    for field in ("price", "area"):
                        np.testing.assert_allclose(run[field][-1], end[field], atol=1e-10, rtol=0)
                    # Keep every fourth time sample, including both ends.
                    prices = run["price"][::4].T
                else:
                    run = triangle(rev, z, samples=60)
                    prices = run["price"].T
                assert tuple(run["edges"]) == (EDGES[::-1] if rev else EDGES)
                assert np.max(np.abs(run["X"][-1])) < 1e-13
                np.testing.assert_allclose(run["A"][-1], 6 * z, atol=1e-13, rtol=0)
                assert run["M"] == 9 * z and np.all(run["price"] > 0)
                assert prices.shape == (3, 541) and np.all(prices > 0)
                np.testing.assert_array_equal(prices[:, 0], np.ones(3))
                np.testing.assert_array_equal(prices[:, -1], run["price"][-1])
                pair.append(prices.tolist())
            data[method][str(cents)] = pair
    assert sum(len(series) for m in data.values() for p in m.values() for series in p) == CURVE_COUNT
    return data


def prefixes():
    run = triangle(samples=1)
    assert Z == .02 and DELTA == .0002 and BP == 10000
    assert np.all(run["loss"][-1] >= DELTA) and np.all(run["X"][-1] == 0)
    out = []
    for k, row in enumerate(distance()):
        net = run["X"][k]
        lo, hi = row["lower"], row["upper"]
        assert row["leg"] == k and hi == (len(EDGES) - k) * Z
        assert lo == math.floor(row["lower_raw"] * 1e6) / 1e6 <= hi
        # Exactness uses a feasible suffix meeting the ledger requirement.
        if k in (8, 9):
            assert sum(abs(net)) / 2 == hi == lo
        out.append(dict(leg=k, net=(net * 100).tolist(), loss=run["bp"][k].tolist(),
                        lower=100 * lo, upper=100 * hi))
    assert len(out) == 10 and out[8]["net"] == [0, 2, -2] and EDGES[8] == (1, 2)
    return out


def json_data(name, obj):
    raw = json.dumps(obj, allow_nan=False, separators=(",", ":")).replace("<", r"\u003c")
    return f'<script type="application/json" id="{name}">{raw}</script>'


def signed(value, suffix, digits=2):
    magnitude = f"{abs(value):.{digits}f}"
    sign = "" if float(magnitude) == 0 else "−" if value < 0 else "+"
    return sign + magnitude + suffix


def polyline(kind, coords):
    points = " ".join(f"{x},{y:.3f}" for x, y in coords)
    return f'<polyline class="rx-{kind}" points="{points}" vector-effect="non-scaling-stroke"/>'


def default_paths(pair):
    """The static homepage and full experiment both start on asset B."""
    scale = math.ceil(max(abs(p - 1) for side in pair for p in side[1]) * 20) * 5
    paths = "".join(polyline(kind, ((j, -(p - 1) * 10000 / scale) for j, p in enumerate(side[1])))
                    for kind, side in zip(("f", "r"), pair))
    return scale, paths


def preview(data):
    pair = data["overlap"]["20"]
    scale, paths = default_paths(pair)
    fwd, rev = [signed(100 * (side[1][-1] - 1), "%") for side in pair]
    return f"""
    <div class="val" aria-live="polite" aria-atomic="true">
      <span class="mint">Forward <b>{fwd}</b></span><span class="reverse">Reverse <b>{rev}</b></span>
    </div>
    <div class="plot">
      <div class="graph">
        <small>+{scale}%</small><small>0%</small><small>−{scale}%</small>
        <svg viewBox="0 -100 540 200" preserveAspectRatio="none" role="img"
             aria-label="Asset B simple returns over execution time">
          <path stroke="#2a3c44" fill="none" d="M0 -100H540 M0 100H540 M135 -100V100 M270 -100V100 M405 -100V100" vector-effect="non-scaling-stroke"/>
          <path stroke="#768891" fill="none" d="M0 0H540" vector-effect="non-scaling-stroke"/>
          <g stroke-width="2.6" fill="none" stroke-linejoin="round">{paths}</g>
        </svg>
      </div>
      <div class="axis"><span>0%</span>Execution time<span>100%</span></div>
    </div>"""


def trades(data):
    pair = data["overlap"]["20"]
    rows = []
    for i, name in enumerate(ASSETS):
        fwd, rev = [signed(100 * (side[i][-1] - 1), "%") for side in pair]
        checked = ' checked' if i == 1 else ''
        rows.append(f"""<tr><th scope="row"><label><input type="radio" name="rx-asset"
          value="{i}" aria-label="Plot asset {name}"{checked} hidden data-rx>{name}</label></th>
          <td class="rx-f">{fwd}</td><td class="rx-r">{rev}</td><td>0¢</td></tr>""")
    scale, paths = default_paths(pair)
    directions = ", ".join(f"{ASSETS[a]}→{ASSETS[b]}" for a, b in EDGES)
    return f"""
<div class="rx rx-trades">
  <p class="eyebrow">Three-asset example · p = K = 1</p>
  <h2>Same nine trades, opposite outcomes</h2>
  <div class="rx-row rx-switches" hidden data-rx>
    <div role="group" aria-label="Execution schedule">
      <button type="button" data-method="overlap" aria-pressed="true">Overlapping</button>
      <button type="button" data-method="sequential" aria-pressed="false">Sequential</button>
    </div>
    <div role="group" aria-label="Amount per trade">
      <button type="button" data-cents="20" aria-pressed="true">20¢</button>
      <button type="button" data-cents="2" aria-pressed="false">2¢</button>
    </div>
  </div>
  <noscript>Overlapping orders of 20¢ each. The chart shows B.</noscript>
  <table aria-label="Final simple returns and net purchases in both orders">
    <thead><tr><th>Asset</th><th class="rx-f"><span class="rx-key">Forward</span></th>
      <th class="rx-r"><span class="rx-key">Reverse</span></th><th>Net buys</th></tr></thead>
    <tbody>{''.join(rows)}</tbody>
  </table>
  <div class="rx-readout"><span id="rx-selected">B · Simple return (%)</span>
    <span id="rx-position">100%</span>
    <span class="rx-f rx-key" id="rx-forward">{signed(100 * (pair[0][1][-1]-1), "%")}</span>
    <span class="rx-r rx-key" id="rx-reverse">{signed(100 * (pair[1][1][-1]-1), "%")}</span>
  </div>
  <div class="rx-ticks">
    <div class="rx-y" aria-hidden="true"><span>+{scale}%</span><span>0%</span><span>−{scale}%</span></div>
    <div class="rx-plot">
      <svg viewBox="0 -100 540 200" preserveAspectRatio="none" aria-hidden="true">{paths}
        <line x1="540" x2="540" y1="-100" y2="100" vector-effect="non-scaling-stroke"/></svg>
      <input type="range" id="rx-cursor" min="0" max="540" value="540" step="1" hidden data-rx
        aria-label="Inspect asset B over normalized execution time">
    </div>
    <div class="rx-x"><span>0%</span><span id="rx-clock">Normalized execution time</span><span>100%</span></div>
  </div>
  <p class="rx-note"><strong id="rx-mode">Numerical replay · Overlapping orders</strong><br>All three dollar balances close. In this example, reversing the order turns three losses into three gains. Share holdings can change.</p>
  <p id="rx-loss" class="rx-note" hidden data-rx></p>
  <div class="rx-row rx-sources">
    <a href="derivations.html#t43">Trade order</a><a href="derivations.html#t16">Dollars and shares</a>
    <a href="paper.html#cor:reversal">Corollary C.4 · Sufficiently small sequential transfers</a>
  </div>
  <details><summary>Trades, units and model</summary>
    <p>Each arrow points from the asset sold to the asset bought. Forward follows {directions}. Reverse reads this list backwards and keeps each arrow intact.</p>
    <p id="rx-schedule">Overlapping orders follow smooth pulses in execution time.</p>
    <p>With F = η = p = K = 1, amounts are in normalized dollars. Each trade transfers <span id="rx-z">$0.20</span>.
    Paired turnover totals <span id="rx-turnover">$1.80</span>. Each asset sees
    <span id="rx-side">$0.60</span> in buys and the same in sales, giving <span id="rx-total">$1.20</span> in gross activity.</p>
    <p>Both curves show the simple return x − 1. A decline gives a negative return and a positive log loss L = −log x. Their magnitudes differ. One basis point (bp) is 0.01%.</p>
    <div class="rx-row rx-sources"><a href="paper.html#eq:triangle">Eq. (3.7) · Nine transfers</a>
      <a href="{BLOB}main/video/flow_curves.py#L18-L42">Overlapping model</a>
      <a href="{BLOB}main/video/model.py#L23-L58">Sequential model</a></div>
  </details>
  {json_data("price-data", data)}
</div>"""


def bound():
    n, p, d = 10, 0, .5
    delta = math.log(n) / (2 - p)
    ceiling = -math.expm1(-delta) * 100
    q = n * (1 - d) ** (2 - p)
    return f"""
<div class="rx rx-bound">
  <h2>How far can all prices fall?</h2>
  <p>Set a target decline d for every asset. Each price must fall by at least d from its fixed benchmark.</p>
  <div class="rx-panel">
    <div class="rx-row rx-fields" hidden data-rx>
      <label>Assets N <input type="number" id="rx-n" min="2" max="100" step="1" value="{n}" required></label>
      <label>Elasticity p <input type="number" id="rx-p" min="0" max="1.9" step="any" value="{p}" required></label>
      <label>Target d (%) <input type="number" id="rx-d" min="0" max="100" step="any" value="{100*d:g}" required></label>
      <button type="button" id="rx-reset">Reset to the paper example</button>
    </div>
    <noscript>The selected target is a decline of at least {100*d:g}% in all {n} assets.</noscript>
    <p role="alert" id="rx-invalid" hidden></p>
    <div id="rx-bound-result">
      <div class="rx-row rx-metrics" aria-live="polite" aria-atomic="true">
        <strong id="rx-verdict">Reached by the construction</strong>
        <span id="rx-ceiling">Upper bound ≈ {ceiling:.7f}%</span>
      </div>
      <div class="rx-rule" style="--ceiling:{ceiling}%">
        <div id="rx-known"></div><div id="rx-possible"></div><div id="rx-excluded"></div>
        <span id="rx-marker" style="left:50%" aria-hidden="true"></span>
        <input id="rx-target" type="range" min="0" max="100" step="0.1" value="50" hidden data-rx
               aria-label="Minimum decline in every asset, percent">
      </div>
      <div class="rx-row rx-scale" aria-hidden="true"><span>0%</span><span>50%</span><span>100%</span></div>
      <div class="rx-row rx-legend">
        <span id="rx-known-label">Reached through 50%</span>
        <span id="rx-possible-label">Unresolved up to the bound</span>
        <span>Excluded above the bound</span>
      </div>
      <p id="rx-comparison">The halving endpoint also meets every weaker target. Q ≤ {q:g} for this target.</p>
      <div id="rx-preset">
        <p><strong>Paper example</strong> · 50% ≤ d* ≤ 1 − 1/√10 ≈ {ceiling:.7f}%.
        Whether the upper bound is attainable remains open.</p>
        <p>The ten-asset complete graph has p = 0, K₀ = 4 × 10<sup>−18</sup>, F = η = 1 and no price bands.
        Prices stay positive, the dollar ledgers close, and turnover and gross share sales are finite in the simultaneous class C₀.</p>
      </div>
    </div>
  </div>
  <p>All price ratios start at one. Trading is paired and recovery runs on activity. The elasticity p measures how the impact response changes with the price level.
  For p &lt; 2, the aggregate bound gives <strong>Q = ∑ xᵢ<sup>2−p</sup> ≥ 1</strong>.
  A target requires Q ≤ N(1 − d)<sup>2−p</sup>. The log-loss ceiling is δ<sub>max</sub> = log N / (2 − p),
  so d ≤ 1 − exp(−δ<sub>max</sub>).</p>
  <div class="rx-row rx-sources">
    <a href="paper.html#thm:aggregate">Theorem B.4 · Aggregate bound</a>
    <a href="paper.html#thm:tenhalf">Construction I · Halving all ten prices</a>
    <a href="paper.html#eq:open-all-bracket">Eq. (S4.1) · Full-coverage bounds</a>
    <a href="derivations.html#t70">Derivation</a>
  </div>
</div>"""


PRESETS = (
    ("Single pair", 2, "AB", 1),
    ("Three-node chain", 3, "AB BC", 3),
    ("Triangle", 3, "AB BC AC", 3),
    ("Triangle + isolated vertex", 4, "AB BC AC", 3),
    ("Triangle + independent pair", 5, "AB BC AC DE", 4),
)


def network():
    options = "".join(f'<option data-nodes="{n}" data-edges="{edges}" data-k="{k}"'
                      f'{" selected" if i == 2 else ""}>{name}</option>'
                      for i, (name, n, edges, k) in enumerate(PRESETS))
    return f"""
<div class="rx rx-network">
  <h3>Which trading networks have positive area capacity?</h3>
  <p>Each edge allows trade in either direction. Pick the number of assets k that must meet the loss target.</p>
  <div class="rx-panel rx-grid">
    <div>
      <div hidden data-rx>
        <label>Network <select id="rx-preset-graph">{options}<option disabled>Custom network</option></select></label>
        <div class="rx-row rx-coverage">
          <label for="rx-k">Coverage k</label>
          <input id="rx-k" type="range" min="1" max="3" value="3" step="1">
          <span id="rx-count">3 of 3</span>
        </div>
        <div id="rx-edges" class="rx-row" role="group" aria-label="Allowed trading pairs"></div>
      </div>
      <p id="rx-sign" aria-live="polite" aria-atomic="true"><strong>Positive second-order capacity</strong>
        for 3 of 3 assets. Component sizes · 3. Vertices in components of size 3 or more · 3. Two-vertex components · 0.</p>
    </div>
    <div id="rx-graph">
      <svg viewBox="0 0 240 200" role="img" aria-label="Triangle with edges A–B, B–C and A–C">
        <path d="M120 25L202 163H38Z"/>
        <circle cx="120" cy="25" r="20"/><circle cx="202" cy="163" r="20"/><circle cx="38" cy="163" r="20"/>
        <text x="120" y="25">A</text><text x="202" y="163">B</text><text x="38" y="163">C</text>
      </svg>
    </div>
  </div>
  <p>Count the vertices in components of size three or more (N<sub>≥3</sub>) and the two-vertex components (n₂).
  With at least one edge and k = ⌈αN⌉, <strong>Γ<sub>α</sub>(G) &gt; 0</strong> exactly when
  N<sub>≥3</sub> &gt; 0 and k ≤ N<sub>≥3</sub> + n₂. For full coverage every component must contain at least three vertices.</p>
  <p>A pair can contribute one positive area, but its two areas sum to zero. Higher-order effects may survive when second-order capacity vanishes.
  This local test uses activity-driven recovery. Section 6 gives a separate sufficient condition with calendar-time recovery.</p>
  <div class="rx-row rx-sources">
    <a href="paper.html#cor:topology-capacity">Corollary 5.4 · Topology criterion</a>
    <a href="paper.html#cor:hybrid-triangles">Corollary 6.2 · Calendar-time recovery</a>
    <a href="derivations.html#t43">Area and turnover</a>
  </div>
</div>"""


def distance_block(rows):
    end = rows[8]
    table = "".join(f'<tr><th scope="row">{a}</th><td>{signed(x, "¢", 0)}</td><td>{signed(loss, "")}</td></tr>'
                    for a, x, loss in zip(ASSETS, end["net"], end["loss"]))
    lines = "".join(polyline(kind, ((row["leg"] * 10, -row[field]) for row in rows))
                    for kind, field in (("f", "lower"), ("r", "upper")))
    return f"""
<div class="rx rx-distance">
  <p class="eyebrow">Distance to crisis · §7</p>
  <h2>How much trading remains?</h2>
  <p>Distance measures the least additional paired turnover needed to meet the loss target and close every dollar ledger.
  It measures neither waiting time nor crash probability and gives no trading signal.</p>
  <p><strong>Fixed example</strong> · Three assets, p = K = 1. Execute the nine forward trades one at a time at 2¢ each.
  All three log losses must reach δ = 0.0002 (2 log bp). Price bands and resource caps do not bind.</p>
  <div class="rx-panel">
    <div class="rx-row rx-steps">
      <strong id="rx-step">8 of 9 trades completed</strong>
      <button type="button" id="rx-prev" hidden data-rx>Previous</button>
      <input type="range" min="0" max="9" step="1" value="8" id="rx-leg" aria-label="Trades completed" hidden data-rx>
      <button type="button" id="rx-next" hidden data-rx>Next</button>
    </div>
    <div class="rx-grid">
      <div>
        <div class="rx-row rx-bracket">
          <span class="rx-f rx-key">Lower bound <b id="rx-lo">{end["lower"]:.4f}¢</b></span>
          <span class="rx-r rx-key">Feasible upper bound <b id="rx-hi">{end["upper"]:.4f}¢</b></span>
        </div>
        <div class="rx-ticks">
          <div class="rx-y" aria-hidden="true"><span>{rows[0]["upper"]:.0f}¢</span><span>9¢</span><span>0¢</span></div>
          <div class="rx-plot">
            <svg viewBox="0 -18 90 18" preserveAspectRatio="none" aria-hidden="true">{lines}
              <line x1="80" x2="80" y1="-18" y2="0" vector-effect="non-scaling-stroke"/></svg>
          </div>
          <div class="rx-x"><span>0</span><span>Completed trades</span><span>9</span></div>
        </div>
      </div>
      <div>
        <table aria-label="Dollar ledger and log loss after each selected trade">
          <thead><tr><th>Asset</th><th>Net buys</th><th>Loss (log bp)</th></tr></thead>
          <tbody>{table}</tbody>
        </table>
        <div aria-live="polite" aria-atomic="true">
          <p id="rx-remaining"><strong>Exact remaining turnover · 2¢</strong></p>
          <p id="rx-proof">Closing the ledger costs at least ½ ∑ |Xᵢ| = 2¢. Selling B to buy C for 2¢ closes all balances and meets all three loss targets.</p>
        </div>
      </div>
    </div>
  </div>
  <p>The lower bound can rise during the sequence. It is rounded down to four decimal places in normalized cents.
  The remaining trades give a feasible upper bound. Table S1 reports steps 0, 3, 5, 7, 8 and 9. The same model supplies the other steps.</p>
  <div class="rx-row rx-sources">
    <a href="paper.html#def:distance">Definition 7.1 · Distance to crisis</a>
    <a href="paper.html#thm:budget">Theorem 7.3 · Remaining budget</a>
    <a href="paper.html#eq:distance-bracket">Eq. (S1.17) · Distance bounds</a>
    <a href="paper.html#tab:distance">Table S1 · Path diagnostics</a>
    <a href="derivations.html#t174">Derivation</a>
    <a href="{BLOB}main/video/model.py#L82-L128">Source</a>
  </div>
  {json_data("prefix-data", rows)}
</div>"""


def blocks(report):
    data = trajectories(report)
    return {"preview": preview(data), "trades": trades(data), "bound": bound(),
            "network": network(), "distance": distance_block(prefixes())}
