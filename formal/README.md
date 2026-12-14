# Lean checks for the frozen preprint

[Manuscript](../paper/paper.pdf) · [Source](../paper/paper.tex) · [Checksums](../SHA256SUMS) · [Axiom report](axioms.txt)

This is a partial formalization of the 14 December 2026 preprint. There are **58 named Lean theorems**, including supporting lemmas. Several definitions and lemmas serve one paper result. The count does not measure the fraction of the paper verified.

| Module | Theorems | What Lean establishes | Inputs and limits |
|---|---:|---|---|
| [Area](Final/Area.lean) | 34 | Exact trapezoid areas, scaling, concatenation, reversal, nine- and ten-trade certificates and a finite bidirectional graph criterion for positive areas at all vertices. | [Path geometry](../paper/paper.tex#L554-L623). Integer amounts in a common unit, with unit trades in the graph theorem. The analytic remainder connecting area to price is outside this proof. |
| [Aggregate](Final/Aggregate.lean) | 4 | Last-contact barrier, aggregate floor, common log-loss ceiling and impossibility of two consecutive market-wide lower closes. | [Structural bounds](../paper/paper.tex#L1123-L1157). Assumes continuous positive prices and the integrated balance for the floor. The rolling result assumes the stated potential comparison. |
| [Distance](Final/Distance.lean) | 13 | Infimum over feasible paths, empty and unattained cases, strict budgets, zero distance and Bellman consistency. | [Distance](../paper/paper.tex#L914-L940). Splitting and joining preserve costs. The zero-distance result takes the closure bound, stability and admissible idling as hypotheses. |
| [Endpoint](Final/Endpoint.lean) | 7 | Share cost, wealth balance, signed residual test, simultaneous coverage and mean criteria, and exclusion from a pointwise loss envelope. | [Dissipation](../paper/paper.tex#L481-L518) and [residual criterion](../paper/paper.tex#L941-L986). Uses the integrated identities, monotonicity and envelope bounds as supplied hypotheses. |

The continuous price equation, full small-turnover expansion, sharp variational coefficient and constructive existence proofs still rely on the manuscript. Numerical and interval checks are separate.

## Rebuild

From the repository root, with Python 3.11 and elan available, run

~~~sh
python checks/freeze.py
cd formal
lake exe cache get
lake build
lake env python ../checks/lean.py
~~~

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [Lake manifest](lake-manifest.json) pins Mathlib and all transitive dependencies. The [audit](../checks/lean.py) checks the source inventory and asks Lean to print the axioms of each named theorem. It rejects incomplete output, proof placeholders and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The [workflow](../.github/workflows/lean.yml) runs the same checks.
