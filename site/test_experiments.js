"use strict";

const { test } = require("node:test");
const assert = require("node:assert/strict");
const { bound, classify, comparison, ceilingLabel, networkResult, format } = require("./experiments.js");

test("paper example keeps construction, unresolved interval and exclusion separate", () => {
  const verdict = d => classify(10, 0, d).verdict;
  const reached = "Reached by the construction";
  const open = "Unresolved by these bounds";
  const excluded = "Excluded by the aggregate bound";
  assert.equal(verdict(0), reached);
  assert.equal(verdict(.5), reached);
  assert.equal(verdict(.5 + Number.EPSILON), open);
  assert.equal(verdict(.6), open);
  const limit = 1 - 1 / Math.sqrt(10);
  assert.equal(verdict(limit - 1e-13), open);
  assert.equal(verdict(limit), open);
  assert.equal(verdict(classify(10, 0, .5).ceiling), open);
  assert.equal(verdict(limit + 1e-13), excluded);
  assert.equal(verdict(.7), excluded);
  assert.match(comparison(classify(10, 0, .7), .7), /Q ≤ 0.9 < 1/);
  assert.match(comparison(classify(10, 0, 1), 1), /Q = 0/);
});

test("exact decimal percentages do not cross the ceiling during unit conversion", () => {
  for (const [n,p,percent] of [[25,1.5,"99.84"],[4,0,"50"],[10,1,"90"],[2,1.9,"99.90234375"],[8,.5,"75"]]) {
    assert.equal(classify(n,p,Number(percent)/100,percent).excluded,false);
    for (const side of [-1,1]) {
      const x=Number(percent)+side*1e-10;
      assert.equal(classify(n,p,x/100,String(x)).excluded,side>0);
    }
  }
  for (const [percent, excluded] of [[99.83,false],[99.84,false],[99.85,true],[100,true]]) {
    assert.equal(classify(25,1.5,percent/100,String(percent)).excluded,excluded);
  }
  assert.equal(classify(25,1.5,99.84/100).excluded,false);
  assert.equal(classify(25,1.5,99.84/100,"99.840000000000001").excluded,true);
  assert.equal(classify(25,1.5,99.84/100,"99.839999999999999").excluded,false);
});

test("the construction stops at exactly half, even when Number rounds the input", () => {
  for (const percent of ["50.000000000000001", "5.0000000000000001E+1", "050.000000000000001"]) {
    const result = classify(10, 0, .5, percent);
    assert.equal(result.verdict, "Unresolved by these bounds");
    assert.doesNotMatch(comparison(result), /halving endpoint/);
  }
  for (const percent of ["50", "49.999999999999999", "5e1"]) {
    const result = classify(10, 0, .5, percent);
    assert.equal(result.verdict, "Reached by the construction");
    assert.match(comparison(result), /halving endpoint/);
  }
});

test("near-total declines use the actual residual for the verdict and its explanation", () => {
  for (const [percent, excluded, q] of [
    ["99.999999999999999", false, 1.9952623149688796],
    ["99.999999999999999999", false, 1],
    ["99.9999999999999999991", true, 0.9 ** 0.1],
    ["100", true, 0], ["1e2", true, 0]
  ]) {
    const result = classify(100, 1.9, Number(percent) / 100, percent);
    assert.equal(result.excluded, excluded, percent);
    assert.ok(Math.abs(result.q - q) < 1e-13);
    assert.equal(comparison(result).includes("A 100% decline"), q === 0);
  }
  const result = classify(100, 1.875, 1, "99.999999999999991");
  assert.ok(result.excluded);
  assert.match(comparison(result), /0\.9869163/);
});

test("decimal and scientific notation agree at either side of the bound", () => {
  for (const [direct, exponent, excluded] of [
    ["99.84", "9984e-2", false],
    ["99.839999999999999", "9.9839999999999999e1", false],
    ["99.840000000000001", "9.9840000000000001e1", true]
  ]) {
    const result = classify(25, 1.5, Number(direct) / 100, direct);
    assert.equal(result.excluded, excluded);
    assert.deepEqual(classify(25, 1.5, Number(exponent) / 100, exponent), result);
  }
});

test("raw input precision is preserved for the elasticity and checked before rounding", () => {
  // With N = 25 and D = 99.84%, p = 1.5 gives equality.
  for (const [p, excluded] of [["1.499999999999999999", true], ["1.50", false],
      ["1.500000000000000001", false], ["0.333333333333333333", true]]) {
    assert.equal(classify("25", p, undefined, "99.84").excluded, excluded);
  }
  for (const args of [["10.00000000000000001", "0", "50"], ["10", "1.9000000000000001", "50"],
    ["10", "0", "100.000000000000000001"], ["10", "0", ""], ["10", "0", "5e9999999"],
    ["10", "0", "-1e-99999"], ["10", "0", "0." + "1".repeat(1000)]]) {
    assert.ok(classify(args[0], args[1], undefined, args[2]).error);
  }
});

test("other parameters use only the necessary condition, including near 100%", () => {
  for (const [n, p, ceiling] of [[4, 0, .5], [10, 1, .9]]) {
    const result = classify(n, p, ceiling);
    assert.equal(result.ceiling, ceiling);
    assert.equal(result.preset, false);
    assert.equal(result.verdict, "Not excluded by this bound");
    assert.equal(classify(n, p, ceiling + 1e-12).verdict, "Excluded by this bound");
  }
  const extreme = classify(100, 1.9, 1);
  assert.equal(extreme.excluded, true);
  assert.equal(classify(100, 1.9, 1 - Number.EPSILON).excluded, false);
  assert.match(ceilingLabel(extreme), /below 100%/);
  for (const args of [[1, 0, 0], [101, 0, 0], [2.5, 0, 0], [4, 2, 1], [4, -1, 0],
    [4, 1.91, 0], [4, NaN, 0], [4, 0, NaN], [4, 0, -.1], [4, 0, 1.1]]) {
    assert.ok(classify(...args).error);
  }
});

test("bound controls reset numerical values, the legend and the paper-only explanation", t => {
  // The range, number inputs and Reset share a single DOM update path.
  const ids = {};
  const input = name => ids[name] ??= {
    value: 0, get valueAsNumber() { return Number(this.value); }, style: {}
  };
  global.document = { getElementById: id => input(id.slice(3)) };
  t.after(() => { delete global.document; });
  input("n").value = 10;
  input("d").value = 50;
  const rule = { style: { setProperty: (k, v) => { rule[k] = v; } } };
  bound({ querySelector: () => rule, querySelectorAll: () => [] });
  input("n").value = 4;
  input("n").oninput();
  for (const id of ["known", "known-label", "preset"]) assert.equal(input(id).hidden, true);
  assert.equal(input("verdict").textContent, "Not excluded by this bound");
  assert.equal(rule["--ceiling"], "50%");
  input("target").value = 70;
  input("target").oninput();
  assert.equal(input("d").value, 70);
  assert.equal(input("verdict").textContent, "Excluded by this bound");
  input("p").value = 2;
  input("p").oninput();
  assert.equal(input("bound-result").hidden, true);
  input("reset").onclick();
  assert.deepEqual(["n", "p", "d", "target"].map(k => input(k).value), [10, 0, 50, 50]);
  for (const id of ["bound-result", "known", "known-label", "preset"]) assert.equal(input(id).hidden, false);
  assert.equal(input("verdict").textContent, "Reached by the construction");
});

test("graph presets, disconnected components and manual edge changes", () => {
  const tri = ["AB", "AC", "BC"];
  for (const [n, edges, k, sizes, positive] of [
    [2, ["AB"], 1, [2], false],
    [3, ["AB", "BC"], 3, [3], true],
    [3, tri, 3, [3], true],
    [4, tri, 3, [3, 1], true],
    [4, tri, 4, [3, 1], false],
    [5, [...tri, "DE"], 4, [3, 2], true],
    [5, [...tri, "DE"], 5, [3, 2], false],
    [5, [...tri, "DE", "CD"], 5, [5], true],
    [5, ["AB", "DE"], 2, [2, 2, 1], false],
    [3, [], 1, [1, 1, 1], null]
  ]) {
    const result = networkResult(n, edges, k);
    assert.deepEqual(result.sizes, sizes);
    assert.equal(result.positive, positive);
  }
});

test("all undirected graphs with two to five assets satisfy the full-coverage equivalence", () => {
  for (let n = 2; n <= 5; n++) {
    const vertices = [..."ABCDE".slice(0, n)];
    const pairs = vertices.flatMap((a, i) => vertices.slice(i + 1).map(b => a + b));
    for (let mask = 1; mask < 2 ** pairs.length; mask++) {
      const edges = pairs.filter((_, i) => mask & (1 << i));
      const { sizes, positive } = networkResult(n, edges, n);
      assert.equal(positive, sizes.every(s => s >= 3));
      assert.equal(sizes.reduce((a, b) => a + b), n);
    }
  }
});

test("simple returns switch scale and sign without rounding prices first", () => {
  assert.equal(format(1, 2), "0.00 bp");
  assert.equal(format(.9831, 20), "−1.69%");
  assert.equal(format(.99976, 2), "−2.40 bp");
  assert.equal(format(1.000348, 2), "+3.48 bp");
});
