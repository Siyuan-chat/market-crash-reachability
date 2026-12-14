# Research status

**14 December 2026 · V22-R3 consolidated theoretical preprint**

[Current source](../submission/v22-triple-crash-criteria/main.tex) · [Build and scope](../submission/v22-triple-crash-criteria/README.md) · [Validation](../submission/v22-triple-crash-criteria/VALIDATION.md).

R3 consolidates the R2 mathematical theory and addresses the [critical internal review](../submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R3.md). All 56 proof blocks and 65 statement blocks are retained, with four corrected/clarified graph hypotheses. The main-text source (recursively expanded) is approximately 44% shorter; technical statements, proofs and evidence are retained in the appendices. The financial discussion distinguishes cohort execution cost, market prices and wealth, and the unequal-calendar comparison demonstrates that the local turnover exponent depends on model symmetry. The exact positive graph capacities, global optimal resources, empirical calibration and independent proof review remain open. No journal submission or new verified rendering is claimed.

## Historical V21 status

**14 December 2026 · V21 analytical reachability revision**

[V21 source](../submission/v21-analytical-reachability/main.tex) · [Build and scope](../submission/v21-analytical-reachability/README.md) · [Arithmetic checks](../scripts/check_v21_analytic.py).

The new analytical construction directly reaches floor(N/2) consecutive lower-limit targets in complete N-asset markets. It gives turnover < 4 floor(N/2), gross sales per asset < 4, and a common rate cap 4/15 for two 20-unit sessions. The sharp uniform-resource classification p<1 holds at 90% coverage in the complete ten-asset market with a suitable fixed K, now in the sequential class with bounded gross share rates. Exact halving in C1, the maximal rolling-limit breadth beyond floor(N/2), optimal budgets, higher-exponent two-asset reachability and global robustness remain open. V21 source has static reference and exact-rational comparison checks; a new PDF/Word rendering and external proof review are not claimed.

## Historical V20 Gate 4 status

**14 December 2026** · V20 · Gate 4 · English review edition

[Read the paper](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) · [Editable Word](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1) · [LaTeX project](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1) · [Exact files](../submission/v20-gate4-siam-review/SHA256SUMS)

The current working paper studies recovery driven by gross trading activity. The [frozen scientific source](../submission/v20-gate3-activity-recovery/main.tex) remains available alongside the [revised English text](../submission/v20-gate4-siam-review/main.tex). The [November review records](../research/v20-gate3/gate4/audit_2026-11-12/GATE4_FINAL_REVIEW_REPORT_ZH.md) describe the earlier bilingual deliverables. Their file hashes refer to those earlier files.

## What has been checked

- The English edition has 12 sections, Appendices A–E, 33 proofs, 65 numbered equations, six figures, two tables and 16 cited works. Word and the SIAM PDF rendered to 35 pages in the preparation environment. Equation numbers remain stable when Word repaginates.
- [The scientific review](../research/v20-gate3/GATE3_SCIENTIFIC_CONTENT_ACCEPTANCE_2026-11-10.md) tracks 43 questions. It records scoped internal checks of the frozen source. [Research notes](../research/README.md) distinguish analytical arguments, numerical examples and interval verification.
- The [Lean project](../formal/README.md) concerns the original result families. Its build does not establish the new activity-driven results. This repository makes no claim of external peer review, journal acceptance or a new archival DOI for V20.

## What remains open

| Register IDs | Remaining question |
|---|---|
| T03, P02, R02 | Determine the full parameter regions for larger exponents, more assets and different graphs. |
| A04 | Determine the sharp all-asset loss at the specified constant-impact parameters. |
| P10, R03 | Resolve the maximum number of repeated lower-limit closes, currently between five and nine, and the minimum feasible rate for five targets. |
| R01 | Extend the conditional perturbation estimates to a global robustness result. |

The [43-item register](../research/v20-gate3/GATE3_43_ITEM_CONTENT_REGISTER.csv) records the precise hypotheses. For fixed archive identifiers, see [Versions](VERSIONS.md). For executable checks, see [Reproduce](../REPRODUCE.md).
