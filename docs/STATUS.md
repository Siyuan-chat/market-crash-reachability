# Research status

**Frozen preprint · 14 December 2026** · [Read](../paper/paper.pdf) · [Dated snapshot](https://github.com/Siyuan-chat/market-crash-reachability/tree/frozen-2026-12-14) · [Earlier editions](VERSIONS.md)

The scientific text was fixed at [9d23b3b](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1). The [original build](https://github.com/Siyuan-chat/market-crash-reachability/actions/runs/49323398475) produced the 71-page PDF distributed here. Its SHA-256 is `ff9f102dd8c0435ef9a7ac231633b462a9ecf32bb13bb8da683af74bf47e803a`.

The 15 December repository cleanup keeps that PDF byte for byte. The [single-file source](../paper/paper.tex) uses descriptive cross-reference labels, local figures, embedded bibliography and an explicit mathrsfs import. Commentary and file paths were normalized. The original single-file source had SHA-256 `94e366553cc9f6ac9d6ef13172bc49b24c7e6fd60fd22481fb9312e06f2e6d7d`. The [manifest](../SHA256SUMS) pins the distributed inputs.

## Verification

- The source and numerical regressions passed. A local pdfLaTeX and BibTeX rebuild produced 71 pages. At a 1,250-pixel long edge, 69 rendered pages matched exactly. Pages 6 and 9 showed small raster differences. The frozen PDF remains authoritative.
- The [current Lean project](../formal/README.md) built with Lean 4.19.0 and the pinned Mathlib revision. Its 58 named theorems passed the axiom audit. The [report](../formal/axioms.txt) covers these modules only.
- [Workflow results](https://github.com/Siyuan-chat/market-crash-reachability/actions) record remote checks. The [reproduction guide](../REPRODUCE.md) lists the local commands.

Future corrections should identify the affected theorem, assumptions and page. Keep the dated tag fixed and assign a new date to any subsequent scientific edition.
