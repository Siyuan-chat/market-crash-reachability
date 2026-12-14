# V21 — Analytical reachability revision

**Siyuan Ye · 14 December 2026 · English SIAM-style working source**

[Main manuscript](main.tex) · [Analytical paired-limit construction](paired_limits.tex) · [Sequential and resource theorems](resource_extensions.tex) · [Exact arithmetic checks](../../scripts/check_v21_analytic.py)

This source edition supersedes V20 for the mathematical statements. The preserved [V20 PDF, Word and source archive](../v20-gate4-siam-review/README.md) are historical deliverables, not V21 files. V21 has not yet been typeset into a new verified PDF or Word document in the revision environment.

## New results

- For any complete N-asset market (or graph containing a maximum-size matching), floor(N/2) assets can close at the lower limit on both of two 20-unit sessions with rolling 25% bands, p=0 and K=2. The constructive proof uses scalar comparison, an invariant interval and the intermediate value theorem. No numerical root or interval certificate is needed.
- The pair turnover is less than 4; cumulative gross sales per asset are less than 4 and gross share rate less than 4/15 almost everywhere. Aggregate turnover scales linearly in the number of pairs. The geometric index loss is strictly positive; the earlier ten-asset certificate has tighter numerical bounds.
- A sequential approximation preserves every edge's total dollars and approximates prices and cumulative gross sales; strict terminal targets persist without simultaneous netting. Exact price equalities and binding path constraints are not claimed by this approximation.
- A share-clock reparameterization produces a uniform finite gross share rate from closed dollar ledgers and uniformly bounded gross sales, without changing the horizon or completed path.
- For ten assets and 90% coverage, p<1 is necessary and sufficient among p>=0 for arbitrary severity with uniform finite turnover, gross inventory and gross share rate budgets, for an appropriate fixed recovery parameter. This is not a classification at every K.
- The abstract, financial interpretation, related-work discussion, Appendix C error estimates and conclusion have been revised. The V20 interval-verified example and frozen archive are retained.

## Build

The source shares the immutable V20 figures and bibliography. From a repository checkout, in this directory, copy the SIAM class and bibliography style from the pinned distribution into the working directory (do not overwrite V20).

```sh
unzip -j ../../third_party/siam/siamonline_250211_complete.zip siamonline250211.cls siamplain.bst -d .
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

Run from repository root:

```sh
python scripts/check_v21_analytic.py
```

The arithmetic checks supplement, but do not replace, the analytical proofs. The V20 numerical examples and two interval implementations retain their original evidence scope. No new formal verification, independent external peer review, numerical optimization, or archival DOI is claimed. Exact halving under the stricter sequential class, the maximal rolling-limit breadth, and optimal resource bounds remain open.
