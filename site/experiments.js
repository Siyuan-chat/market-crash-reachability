(() => {
  "use strict";

  const paper = Object.freeze({ n: 10, p: 0, d: 0.5 });
  // A percentage division can push equality one ULP above the computed ceiling.
  // Near the boundary use the entered decimal, not a rounded display value.
  // For 2-p = r/s, Q < 1 is equivalent to N^s (1-d)^r < 1.
  function exactExclusion(n, p, percent) {
    const match = /^(\d{1,3})(?:\.(\d{0,36}))?$/.exec(String(percent));
    if (!match || Number(p.toFixed(6)) !== p) return null;
    const r = 2000000 - Math.round(1000000 * p), s = 1000000;
    function gcd(a, b) { return b ? gcd(b, a % b) : a; }
    const common = gcd(r, s);
    if (s / common > 1000) return null;
    const scale = 10n ** BigInt(2 + (match[2] || "").length);
    const price = scale - BigInt(match[1] + (match[2] || ""));
    return BigInt(n) ** BigInt(s / common) * price ** BigInt(r / common) < scale ** BigInt(r / common);
  }

  function classify(n, p, d, percent) {
    if (!Number.isInteger(n) || n < 2 || n > 100) return { error: "Enter a whole number of assets from 2 to 100." };
    if (p >= 2) return { error: "This inequality requires p < 2. Choose p from 0 to 1.9 here." };
    if (!Number.isFinite(p) || p < 0 || p > 1.9) return { error: "Enter an elasticity from 0 to 1.9." };
    if (!Number.isFinite(d) || d < 0 || d > 1) return { error: "Enter a target from 0 to 100 percent." };
    const delta = Math.log(n) / (2 - p);
    const ceiling = -Math.expm1(-delta);
    // Keep the residual price when the displayed ceiling would round to 100%.
    const residual = Math.exp(-delta);
    const preset = n === paper.n && p === paper.p;
    // A guard band is conservative for elasticities outside the exact branch.
    const near = Math.abs(d - ceiling) <= 8 * Number.EPSILON;
    const exact = near && (percent !== undefined || d !== ceiling)
      ? exactExclusion(n, p, percent ?? d * 100) : null;
    const excluded = d === 1 || (exact ?? (d > ceiling && !near));
    let verdict;
    if (preset) {
      verdict = d <= paper.d ? "Reached by the construction"
        : excluded ? "Excluded by the aggregate bound" : "Unresolved by these bounds";
    } else {
      verdict = excluded ? "Excluded by this bound" : "Not excluded by this bound";
    }
    const q = d === 1 ? 0 : Math.exp(Math.log(n) + (2 - p) * Math.log1p(-d));
    return { preset, ceiling, residual, excluded, verdict, q };
  }

  function ceilingLabel({ ceiling, residual }) {
    const pct = 100 * ceiling;
    if (pct.toFixed(7) === "100.0000000") {
      return "Upper bound below 100% by ≈ " + (100 * residual).toExponential(3) + " percentage points";
    }
    return "Upper bound ≈ " + Number(pct.toFixed(7)) + "%";
  }

  function comparison({ q, excluded, preset }, d) {
    const limit = Number(q.toPrecision(7));
    if (d === 1) return "A 100% decline would require Q = 0. Prices must stay positive.";
    if (excluded) {
      if (preset && d === .7) return "The target requires Q ≤ " + limit + " < 1, contradicting the aggregate bound.";
      return limit === 1 ? "Using unrounded values, the target forces Q below 1."
        : "The target forces Q below 1. The largest Q it allows is approximately " + limit + ".";
    }
    const info = limit === 1 ? "The target does not force Q below 1."
      : "The target permits Q up to approximately " + limit + ".";
    if (preset && d <= paper.d) return "The halving endpoint also meets every weaker target. " + info;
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

  function trades(root) {
    const data = values("price-data");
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
      const target = d.valueAsNumber / 100;
      const result = classify(n.valueAsNumber, p.valueAsNumber, target, d.value);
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
      text("comparison", comparison(result, target));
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
