# When Can Markets Crash Without News?

**Siyuan Ye · V22-R7 Final · English theoretical preprint · 14 December 2026**

## Read the final paper — V22-R7 Final

**[Final single-file LaTeX](submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex)** · [Modular manuscript](submission/v22-triple-crash-criteria/main.tex) · [Technical appendices](submission/v22-triple-crash-criteria/appendix_r5.tex) · [Validation](submission/v22-triple-crash-criteria/VALIDATION.md) · [Final source audit](submission/v22-triple-crash-criteria/SOURCE_AUDIT_R7_FINAL.json)

The author has frozen the final scientific text after the last editorial review. The full TeX contains all twelve included manuscript modules and both bibliography databases. [Fixed final source](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1) · [Final build and checks (PR #86)](https://github.com/Siyuan-chat/market-crash-reachability/pull/86/checks). The existing R5 PDF is historical; the final PDF must be generated from the fixed final source.

## Scientific contribution

The paper studies conditional reachability of systemic price losses under fixed fundamentals and closed executed-dollar ledgers. Nonnegative share-round-trip costs from the benchmark state coexist with order-dependent price losses. Signed path-area geometry gives a graph-only variational capacity and a sharp small-target turnover law. Degenerate homogeneous two-asset markets exhibit cubic or quartic loss orders. Global analytical constructions, structural barriers, hybrid-recovery comparisons and remaining-budget certificates delimit the mechanism.

R7 consolidates the second adversarial review with concise affirmative academic prose, the complete central proofs and analytic diagnostics in the main text, and an improved remaining-budget exclusion bound. Eight main sections and eight supporting appendices retain all 71 mathematical statements and 61 proof blocks.

[Version history](docs/VERSIONS.md) · [R7 review response](submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R7.md)

## Historical editions

The following are earlier versions, not the current V22-R7 source.

### V22-R5 rendered edition

[Read R5 PDF](submission/v22-triple-crash-criteria/V22_R5_EN_Review.pdf) · [Build provenance](submission/v22-triple-crash-criteria/V22_R5_PDF_BUILD.txt) · [Fixed R5 source](https://github.com/Siyuan-chat/market-crash-reachability/commit/85df7f0effafc44f0b78b60ce6a8269bb2fe1e24). The 68-page R5 rendering is a historical review PDF, not the final rendering.

### V21 analytical reachability source

**Siyuan Ye · V21 · Analytical reachability revision · 14 December 2026**

**V21 mathematical manuscript:** [V21 LaTeX source](submission/v21-analytical-reachability/main.tex) · [Build and theorem scope](submission/v21-analytical-reachability/README.md) · [Analytical construction](submission/v21-analytical-reachability/paired_limits.tex) · [Resource classification](submission/v21-analytical-reachability/resource_extensions.tex)

V21 proves a scalable two-session lower-limit construction for floor(N/2) assets in any complete N-asset market, with exact dollar closure and per-asset gross sales and rate bounds independent of N. It also proves sequential approximation, a share-clock rate bound, and the sharp uniform-inventory exponent threshold p<1 for ten assets and 90% coverage at suitable recovery parameters. The source is retained; a new V21 PDF and Word file have not yet been built and verified. 

### V20 rendered edition

Siyuan Ye · V20 · Gate 4 · English working manuscript · 14 December 2026

**[Read historical V20 PDF](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf)** · **[Download Word](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1)** · **[Download LaTeX](submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1)**

[Browse the source](submission/v20-gate4-siam-review/main.tex) · [Build instructions](submission/v20-gate4-siam-review/README.md) · [Checksums](submission/v20-gate4-siam-review/SHA256SUMS) · [Version history](docs/VERSIONS.md)

## Explore the repository

| Goal | Start here |
|---|---|
| Understand the model and its open questions | [Research overview](docs/RESEARCH_OVERVIEW.md) · [Current status](docs/STATUS.md) |
| Trace a proof or a numerical result | [Research records](research/README.md) · [Verification guide](verification/README.md) |
| Rebuild the paper or run checks | [Reproduction guide](REPRODUCE.md) · [Technical notes](docs/REPRODUCIBILITY.md) |
| Compare editions or choose a citation | [English editions](submission/README.md) · [Archive identities](docs/VERSIONS.md) |
| Read earlier translations | [中文](translations/zh-CN/README.md) · [日本語](translations/ja/README.md) · [Translation scope](translations/README.md) |
| Locate data, proofs, software and archived material | [Directory map](docs/REPOSITORY_STRUCTURE.md) · [Documentation index](docs/README.md) |

## Reproduce

From the root of a Git checkout, run these Python 3.11 checks. They use the standard library and require no network access.

```sh
python scripts/check_documentation.py
python scripts/check_revision_hashes.py
python scripts/check_v20_review.py
python submission/v22-triple-crash-criteria/check_v22.py
```

The [frozen Gate 3 source](submission/v20-gate3-activity-recovery/main.tex) and the [English Gate 4 revision](submission/v20-gate4-siam-review/README.md) serve different purposes. Use the latter for the historical V20 paper and the former to reproduce the November audits. Use the current V22-R7 source for the latest manuscript. The [Lean proofs](formal/README.md) cover selected earlier results under their recorded hypotheses. The current V22-R7 manuscript is **not Lean-formalized** as a whole.

## Citation and rights

Cite Siyuan Ye, *When Can Markets Crash Without News?*, V22-R7 Final, 14 December 2026, [fixed final source](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1). See [version identities](docs/VERSIONS.md) for historical citations. The [V14-R1 PDF](submission/v14-turnover-dissipation/manuscript.pdf) has its own [manuscript-build.json](submission/v14-turnover-dissipation/manuscript-build.json). The [V14 deposit](https://doi.org/10.5281/zenodo.23478787) and [software citation](CITATION.cff) identify historical snapshots. R7 has no separate archival DOI or journal acceptance.

The [MIT license](LICENSE) covers the software. See [NOTICE.md](NOTICE.md) for manuscripts, figures, data and third-party materials. [Report a correction](CONTRIBUTING.md).
