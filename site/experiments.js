(() => {
  "use strict";

  const paper = Object.freeze({ n: 10, p: 0, d: 0.5 });
  // Keep the decimal from the input, including scientific notation. Bound the
  // size of both the significand and the power of ten before allocating BigInts.
  function decimal(value) {
    const raw = String(value).trim();
    if (!raw || raw.length > 160) return null;
    const match = /^([+-]?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(raw);
    if (!match || !(match[2] || match[3])) return null;
    const fraction = match[3] || "";
    const places = fraction.length - Number(match[4] || 0);
    if (Math.abs(places) > 128) return null;
    const digits = BigInt(match[1] + match[2] + fraction);
    if (places < 0) return [digits * 10n ** BigInt(-places), 1n];
    return [digits, 10n ** BigInt(places)];
  }

  function reduce(a, b) {
    let x = a, y = b;
    while (y) [x, y] = [y, x % y];
    return [a / x, b / x];
  }

  // Positive integers in [lo, hi] times 2^shift. Products stay exact up to
  // 1024 bits. Beyond that, round both endpoints outwards. This bounds the
  // work even when a decimal elasticity gives a very large exponent.
  function multiply(a, b) {
    const lo = a.lo * b.lo, hi = a.hi * b.hi;
    const drop = BigInt(Math.max(0, hi.toString(2).length - 1024));
    return { lo: lo >> drop, hi: ((hi - 1n) >> drop) + 1n, shift: a.shift + b.shift + drop };
  }

  function power(base, exponent) {
    let factor = { lo: base, hi: base, shift: 0n };
    let result = { lo: 1n, hi: 1n, shift: 0n };
    while (exponent > 0n) {
      if (exponent & 1n) result = multiply(result, factor);
      exponent >>= 1n;
      if (exponent) factor = multiply(factor, factor);
    }
    return result;
  }

  // For 2-p = r/s and residual price a/b, Qmax < 1 iff N^s a^r < b^r.
  function exclusion(n, a, b, r, s) {
    if (a === 0n) return true;
    const left = multiply(power(n, s), power(a, r));
    const right = power(b, r);
    const gap = left.shift - right.shift;
    if (gap > 1024n) return false;
    if (gap < -1024n) return true;
    const l = gap > 0n ? gap : 0n, h = gap < 0n ? -gap : 0n;
    if ((left.hi << l) < (right.lo << h)) return true;
    if ((left.lo << l) >= (right.hi << h)) return false;
    return null;
  }

  function classify(n, p, d, percent) {
    // The UI always supplies the raw percent. Numeric callers may supply a ratio.
    const count = decimal(n), elasticity = decimal(p), target = decimal(percent ?? d * 100);
    if (!count || count[0] % count[1] || count[0] < 2n * count[1] || count[0] > 100n * count[1]) {
      return { error: "Enter a whole number of assets from 2 to 100." };
    }
    if (!elasticity || elasticity[0] < 0n || 10n * elasticity[0] > 19n * elasticity[1]) {
      return { error: "Enter an elasticity from 0 to 1.9." };
    }
    if (!target) return { error: "Enter a decimal percentage with at most 128 decimal places and 160 characters." };
    const [amount, scale] = target;
    const total = 100n * scale;
    if (amount < 0n || amount > total) return { error: "Enter a target from 0 to 100 percent." };

    const assets = count[0] / count[1];
    const [a, b] = reduce(total - amount, total);
    const [r, s] = reduce(2n * elasticity[1] - elasticity[0], elasticity[1]);
    const excluded = exclusion(assets, a, b, r, s);
    if (excluded === null) {
      return { error: "Insufficient numerical precision to compare this target with the bound." };
    }
    const preset = assets === BigInt(paper.n) && elasticity[0] === 0n;
    const reached = preset && 2n * amount <= total;
    let verdict;
    if (preset) {
      verdict = reached ? "Reached by the construction"
        : excluded ? "Excluded by the aggregate bound" : "Unresolved by these bounds";
    } else {
      verdict = excluded ? "Excluded by this bound" : "Not excluded by this bound";
    }
    // Only the display uses floating point. Form the residual before conversion
    // so e.g. a price ratio of 1e-20 can never be replaced by zero.
    const exponent = Number(r) / Number(s);
    const residual = Number(assets) ** (-1 / exponent);
    const ceiling = 1 - residual;
    const q = Number(assets) * (Number(a) / Number(b)) ** exponent;
    return { preset, ceiling, residual, excluded, verdict, q, reached,
      totalLoss: a === 0n, seventy: preset && amount === 70n * scale };
  }

  function ceilingLabel({ ceiling, residual }) {
    const pct = 100 * ceiling;
    if (pct.toFixed(7) === "100.0000000") {
      return "Upper bound below 100% by ≈ " + (100 * residual).toExponential(3) + " percentage points";
    }
    return "Upper bound ≈ " + Number(pct.toFixed(7)) + "%";
  }

  function comparison({ q, excluded, reached, totalLoss, seventy }) {
    const limit = Number(q.toPrecision(7));
    if (totalLoss) return "A 100% decline would require Q = 0. Prices must stay positive.";
    if (excluded) {
      if (seventy) return "The target requires Q ≤ " + limit + " < 1, contradicting the aggregate bound.";
      return limit === 1 ? "Using unrounded values, the target forces Q below 1."
        : "The target forces Q below 1. The largest Q it allows is approximately " + limit + ".";
    }
    const info = limit === 1 ? "The target does not force Q below 1."
      : "The target permits Q up to approximately " + limit + ".";
    if (reached) return "The halving endpoint also meets every weaker target. " + info;
    return info + " The inequality alone cannot establish reachability.";
  }

  function networkResult(n, pairs, k) {
    const visited = new Set();
    const sizes = [];
    for (const node of "ABCDE".slice(0, n)) {
      if (visited.has(node)) continue;
      const pending = [node];
      let size = 0;
      while (pending.length) {
        const a = pending.pop();
        if (visited.has(a)) continue;
        visited.add(a);
        size++;
        for (const [i, j] of pairs) {
          if (a === i) pending.push(j);
          if (a === j) pending.push(i);
        }
      }
      sizes.push(size);
    }
    const large = sizes.reduce((total, s) => total + (s >= 3 ? s : 0), 0);
    const twos = sizes.filter(s => s === 2).length;
    const positive = pairs.length ? large > 0 && k <= large + twos : null;
    return { sizes: sizes.sort((a, b) => b - a), large, twos, positive };
  }

  const byId = id => document.getElementById("rx-" + id);
  const values = id => JSON.parse(document.getElementById(id).textContent);
  const text = (id, label) => { byId(id).textContent = label; };
  const reveal = root => root.querySelectorAll("[data-rx]").forEach(el => { el.hidden = false; });
  const signed = (value, digits) => {
    const magnitude = Math.abs(value).toFixed(digits);
    return (Number(magnitude) === 0 ? "" : value < 0 ? "−" : "+") + magnitude;
  };
  const format = (price, cents) => signed((price - 1) * (cents === 20 ? 100 : 10000), 2)
    + (cents === 20 ? "%" : " bp");

  function drawReturns(curves, cents, ticks, paths) {
    const unit = cents === 20 ? "%" : "bp";
    const factor = cents === 20 ? 100 : 10000;
    const step = cents === 20 ? 5 : 50;
    const max = Math.max(...curves.flat().map(p => Math.abs(p - 1) * factor));
    const scale = step * Math.ceil(max / step);
    const suffix = unit === "%" ? unit : " " + unit;
    ticks[0].textContent = "+" + scale + suffix;
    ticks[1].textContent = "0" + suffix;
    ticks[2].textContent = "−" + scale + suffix;
    curves.forEach((prices, i) => {
      const points = prices.map((p, j) => j + "," + (-(p - 1) * factor * 100 / scale).toFixed(3));
      paths[i].setAttribute("points", points.join(" "));
    });
  }

  function preview(pair) {
    const chart = document.getElementById("demo");
    const buttons = chart.querySelectorAll("[data-asset]");
    const labels = chart.querySelectorAll(".val b");
    const link = chart.querySelector("#run");
    function plot(index) {
      const asset = buttons[index].dataset.asset;
      buttons.forEach((button, i) => button.setAttribute("aria-pressed", i === index));
      const curves = pair.map(side => side[index]);
      drawReturns(curves, 20, chart.querySelectorAll(".graph small"), chart.querySelectorAll("polyline"));
      curves.forEach((prices, i) => { labels[i].textContent = format(prices.at(-1), 20); });
      chart.querySelector("svg").setAttribute("aria-label", "Asset " + asset + " simple returns over execution time");
      link.href = "?schedule=overlap&cents=20&asset=" + asset + "#trades";
    }
    buttons.forEach((button, i) => { button.onclick = () => plot(i); });
    const asset = new URLSearchParams(location.search).get("asset");
    const index = ["A", "B", "C"].indexOf(asset);
    plot(index < 0 ? 1 : index);
  }

  function trades(root) {
    const data = values("price-data");
    preview(data.overlap[20]);
    const body = root.querySelector("tbody");
    const cursor = byId("cursor");
    const paths = root.querySelectorAll("polyline");
    const line = root.querySelector("line");
    const ticks = root.querySelector(".rx-y").children;
    const assetChoices = root.querySelectorAll("[name=rx-asset]");
    const params = new URLSearchParams(location.search);
    let cents = params.get("cents") === "2" ? 2 : 20;
    let method = params.get("schedule") === "sequential" ? "sequential" : "overlap";
    const queryAsset = ["A","B","C"].indexOf(params.get("asset"));
    let asset = queryAsset < 0 ? 1 : queryAsset;
    let curves;

    function inspect() {
      const index = cursor.valueAsNumber;
      const pct = Number((100 * index / cursor.max).toFixed(1)) + "%";
      const [f, r] = curves.map(c => format(c[index], cents));
      line.setAttribute("x1", index);
      line.setAttribute("x2", index);
      text("position", pct);
      text("forward", f);
      text("reverse", r);
      cursor.setAttribute("aria-valuetext", pct + ", Forward " + f + ", Reverse " + r);
    }

    function update() {
      const selected = "ABC"[asset];
      const sequential = method === "sequential";
      const pair = data[method][cents];
      const unit = cents === 20 ? "%" : "bp";
      const clock = sequential ? "Share of paired turnover completed" : "Normalized execution time";
      const money = factor => "$" + (factor * cents / 100).toFixed(2);
      root.querySelectorAll("[data-method]").forEach(b =>
        b.setAttribute("aria-pressed", b.dataset.method === method));
      root.querySelectorAll("[data-cents]").forEach(b =>
        b.setAttribute("aria-pressed", Number(b.dataset.cents) === cents));
      assetChoices.forEach((input, i) => {
        input.checked = i === asset;
        for (const [j, side] of pair.entries()) body.rows[i].cells[1 + j].textContent = format(side[i].at(-1), cents);
      });
      curves = pair.map(side => side[asset]);
      drawReturns(curves, cents, ticks, paths);
      text("selected", selected + " · Simple return (" + unit + ")");
      body.parentElement.setAttribute("aria-label",
        (sequential ? "Sequential" : "Overlapping") + " " + cents +
        "¢ orders. Final simple returns in " + unit + " and net purchases in both orders.");
      text("clock", clock);
      text("mode", "Numerical replay · " + (sequential ? "Sequential" : "Overlapping") + " orders");
      const loss = -10000 * Math.log(curves[0].at(-1));
      text("loss", selected + " · Forward log loss  " + loss.toFixed(2) + " log bp  (−log x × 10,000)");
      text("z", money(1));
      text("side", money(3));
      text("total", money(6));
      text("turnover", money(9));
      text("schedule", sequential
        ? "Sequential execution completes each transfer before the next begins. The horizontal axis tracks paired turnover."
        : "Overlapping orders follow smooth pulses in execution time.");
      cursor.setAttribute("aria-label", "Inspect asset " + selected + " · " + clock + " · " + cents + "¢ trades");
      cursor.value = cursor.max;
      inspect();
    }

    root.querySelectorAll("[data-method]").forEach(b => {
      b.onclick = () => { method = b.dataset.method; update(); };
    });
    root.querySelectorAll("[data-cents]").forEach(b => {
      b.onclick = () => { cents = Number(b.dataset.cents); update(); };
    });
    assetChoices.forEach((input, i) => {
      input.onchange = () => { asset = i; update(); };
      body.rows[i].onclick = event => {
        if (!event.target.closest("label")) { input.focus(); input.click(); }
      };
    });
    cursor.oninput = inspect;
    cursor.onpointermove = e => {
      if (e.pointerType !== "mouse" || e.buttons) return;
      const rect = cursor.getBoundingClientRect();
      cursor.value = Math.round((e.clientX - rect.left) * cursor.max / rect.width);
      inspect();
    };
    cursor.onpointerleave = () => {
      if (document.activeElement !== cursor) { cursor.value = cursor.max; inspect(); }
    };
    update();
    reveal(root);
  }

  function bound(root) {
    const [n, p, d, slider] = ["n", "p", "d", "target"].map(byId);
    function update() {
      const result = classify(n.value, p.value, undefined, d.value);
      const invalid = Boolean(result.error);
      byId("invalid").hidden = !invalid;
      byId("bound-result").hidden = invalid;
      text("invalid", result.error || "");
      if (invalid) return;
      const { preset, ceiling, verdict } = result;
      slider.value = d.value;
      byId("marker").style.left = d.valueAsNumber + "%";
      root.querySelector(".rx-rule").style.setProperty("--ceiling", (100 * ceiling) + "%");
      ["known", "known-label", "preset"].forEach(id => { byId(id).hidden = !preset; });
      text("possible-label", preset ? "Unresolved up to the bound" : "Not excluded by this bound");
      text("verdict", verdict);
      text("ceiling", ceilingLabel(result));
      text("comparison", comparison(result));
    }
    slider.oninput = () => { d.value = slider.value; update(); };
    for (const field of [n, p, d]) field.oninput = update;
    byId("reset").onclick = () => {
      n.value = paper.n; p.value = paper.p; d.value = paper.d * 100;
      update();
    };
    update();
    reveal(root);
  }

  function drawGraph(nodes, pairs) {
    const svg = byId("graph").querySelector("svg");
    const coords = {};
    nodes.forEach((node, i) => {
      const angle = (2 * i * Math.PI / nodes.length) + (nodes.length === 2 ? 0 : -Math.PI / 2);
      coords[node] = [120 + Math.cos(angle) * 90, 100 + Math.sin(angle) * 75];
    });
    function add(name, props) {
      const element = document.createElementNS(svg.namespaceURI, name);
      for (const [key, value] of Object.entries(props)) element.setAttribute(key, value);
      svg.appendChild(element);
      return element;
    }
    svg.replaceChildren();
    for (const [i, j] of pairs) add("path", { d: "M" + coords[i] + "L" + coords[j] });
    for (const node of nodes) {
      const [x, y] = coords[node];
      add("circle", { cx: x, cy: y, r: 20 });
      add("text", { x, y }).textContent = node;
    }
    const edges = pairs.length ? pairs.map(([i, j]) => i + "–" + j).join(", ") : "none";
    svg.setAttribute("aria-label", "Assets " + nodes.join(", ") + ". Allowed pairs " + edges + ".");
  }

  function network(root) {
    const menu = byId("preset-graph");
    const box = byId("edges");
    const range = byId("k");
    let nodes;
    function update() {
      const pairs = Array.from(box.querySelectorAll(":checked"), input => input.value);
      const k = range.valueAsNumber;
      const counts = k + " of " + nodes.length;
      const { sizes, large, twos, positive } = networkResult(nodes.length, pairs, k);
      drawGraph(nodes, pairs);
      text("count", counts);
      range.setAttribute("aria-valuetext", counts + " assets");
      const summary = document.createElement("strong");
      summary.textContent = positive === null ? "No edges" :
        (positive ? "Positive" : "Zero") + " second-order capacity";
      const reason = positive === null ? ". No nonzero history of unit turnover exists." : " for " + counts + " assets.";
      byId("sign").replaceChildren(summary, reason + " Component sizes · " + sizes.join(", ")
        + ". Vertices in components of size 3 or more · " + large + ". Two-vertex components · " + twos + ".");
    }
    function choose() {
      const { edges, k, nodes: number } = menu.selectedOptions[0].dataset;
      nodes = [..."ABCDE".slice(0, Number(number))];
      range.max = number;
      range.value = k;
      box.replaceChildren();
      nodes.forEach((a, index) => {
        for (const b of nodes.slice(index + 1)) {
          const label = document.createElement("label");
          const input = document.createElement("input");
          input.type = "checkbox";
          input.value = a + b;
          input.checked = edges.split(" ").includes(input.value);
          label.append(input, a + "–" + b);
          box.append(label);
        }
      });
      update();
    }
    box.onchange = () => { menu.selectedIndex = menu.length - 1; update(); };
    menu.onchange = choose;
    range.oninput = update;
    menu.selectedIndex = Array.from(menu.options).findIndex(o => o.defaultSelected);
    choose();
    reveal(root);
  }

  function distance(root) {
    const rows = values("prefix-data");
    const slider = byId("leg");
    const prev = byId("prev"), next = byId("next");
    const ledger = root.querySelector("tbody");
    const line = root.querySelector("line");
    function update() {
      const k = slider.valueAsNumber;
      const { net, loss, lower, upper } = rows[k];
      const count = k + " of 9 trades completed";
      text("step", count);
      slider.setAttribute("aria-valuetext", count);
      prev.disabled = k === 0;
      next.disabled = k === 9;
      for (const [i, amount] of net.entries()) {
        ledger.rows[i].cells[1].textContent = signed(amount, 0) + "¢";
        ledger.rows[i].cells[2].textContent = signed(loss[i], 2);
      }
      line.setAttribute("x1", k * 10);
      line.setAttribute("x2", k * 10);
      text("lo", lower.toFixed(4) + "¢");
      text("hi", upper.toFixed(4) + "¢");
      // Only these two prefixes have an exact certificate, independent of rounding.
      const heading = document.createElement("strong");
      if (k === 8 || k === 9) {
        heading.textContent = "Exact remaining turnover · " + upper + "¢";
        text("proof", k === 8
          ? "Closing the ledger costs at least ½ ∑ |Xᵢ| = 2¢. Selling B to buy C for 2¢ closes all balances and meets all three loss targets."
          : "All three losses exceed 2 log bp, and every balance is zero. The target has been met.");
      } else {
        heading.textContent = "Remaining turnover · " + lower.toFixed(4) + "¢ to " + upper.toFixed(4) + "¢";
        text("proof", "The remaining " + (9 - k) + " transfers of 2¢ each close all balances and meet the target.");
      }
      byId("remaining").replaceChildren(heading);
    }
    prev.onclick = () => { slider.stepDown(); update(); };
    next.onclick = () => { slider.stepUp(); update(); };
    slider.oninput = update;
    update();
    reveal(root);
  }

  if (typeof document === "undefined") {
    module.exports = { bound, classify, comparison, ceilingLabel, networkResult, format };
    return;
  }
  trades(document.querySelector(".rx-trades"));
  bound(document.querySelector(".rx-bound"));
  network(document.querySelector(".rx-network"));
  distance(document.querySelector(".rx-distance"));
})();
