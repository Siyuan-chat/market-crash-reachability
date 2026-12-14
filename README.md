# When Can Markets Crash Without News?

**Siyuan Ye · V22-R5 · English theoretical preprint · 14 December 2026**

## Read the current paper — V22-R5

| Format | Access |
|---|---|
| **Full review PDF** | [Open V22-R5 PDF when published](https://github.com/Siyuan-chat/market-crash-reachability/blob/main/submission/v22-triple-crash-criteria/V22_R5_EN_Review.pdf) · [PDF build status and downloadable artifacts](https://github.com/Siyuan-chat/market-crash-reachability/actions/runs/49274500151) |
| **Complete LaTeX source** | [Main text](submission/v22-triple-crash-criteria/main.tex) · [Technical appendices](submission/v22-triple-crash-criteria/appendix_r5.tex) · [All source files](submission/v22-triple-crash-criteria/) |
| **Reproduction and validation** | [Build instructions and scope](submission/v22-triple-crash-criteria/README.md) · [Validation record](submission/v22-triple-crash-criteria/VALIDATION.md) · [R5 preservation audit](submission/v22-triple-crash-criteria/SOURCE_AUDIT_R5.json) |

The PDF links refer to the R5 review build, not the older V20 rendering. The direct PDF file becomes available only when the build has succeeded and the generated file has been committed to main. The source is already available. Check the build record for its current status; use the PDF artifact if available before the file is committed.

**Fixed mathematical source:** [85df7f0 — merged R5](https://github.com/Siyuan-chat/market-crash-reachability/commit/85df7f0effafc44f0b78b60ce6a8269bb2fe1e24). The review PDF is built from that source. R5 is a working preprint, not a journal submission.

## Abstract

Can broad market prices fall while fundamental values remain fixed and each asset's executed-dollar ledger closes? We study a deterministic paired-transfer model with activity-driven price recovery. A generalized price coordinate separates direct flow from path-dependent recovery. The signed area of a closed trading history controls its leading price loss; a graph-only variational capacity characterizes positive second-order reachability and the sharp small-target turnover coefficient. Structural barriers and resource inequalities bound losses, while analytical constructions demonstrate severe partial and full coverage and repeated lower closes under specified constraints. From a current admissible state, we define a minimum remaining-turnover distance to the terminal crisis set and give exact residual path requirements and computable budget-dependent exclusion bounds. These results concern conditional stress reachability, not endogenous order generation, universal order-book behavior or crash probabilities.

## Main results at a glance

| Scientific question | V22-R5 result |
|---|---|
| Can prices fall despite fixed fundamentals and closed dollar ledgers? | A signed path-area term governs leading losses. Admissible sequential constructions establish existence under specified graph and response assumptions. |
| How deep and broad can losses be? | Scalar price floors, aggregate bounds, recovery-adjusted resource inequalities and rolling-limit breadth bounds delimit reachable terminal states. |
| How much turnover is needed? | The sharp small-target critical-turnover coefficient is characterized by a graph-only path-area capacity, when that capacity is positive. |
| How far is a current state from a specified crisis? | A conditional minimum remaining-turnover distance, residual path deficit and upper loss envelope provide necessary budget-exclusion and distance bounds. |

The leading local law and critical turnover are

$$
L_i(T)=\frac{\kappa}{D_F}\mathcal P_i+O(M^3),
\qquad
\mathcal P_i=\int_0^T X_i\,dA_i,
$$

$$
M_{\mathrm{crit}}(\alpha,\delta)
=\sqrt{\frac{D_F}{\kappa\Gamma_\alpha(G)}}\sqrt{\delta}+O(\delta),
\qquad \Gamma_\alpha(G)>0.
$$

These are results for the stated effective price law and execution constraints, not a universal theorem for real order books or a legal-compliance certification. The general state-dependent distance is bounded, not evaluated in closed form.

## Reading guide

R5 concentrates the scientific argument in seven sections, with complete technical details in eight appendices. The main-text source is 70.7% shorter than R4; all 69 formal mathematical statements and 59 proofs are preserved across the complete manuscript. This is a source-based comparison, not a PDF page-count claim.

| Main text | Supporting appendices |
|---|---|
| 1. Introduction | A. Model conventions, economic interpretation and literature |
| 2. The activity-driven paired-dollar market | B. Structural and resource estimates |
| 3. Path geometry and existence of loss paths | C. Path geometry and low-turnover classification |
| 4. Structural and resource bounds; global constructions | D. Variational critical-turnover analysis |
| 5. Critical turnover: a variational characterization | E. Current-state distance certificates |
| 6. Distance from the current state to crisis | F. Global constructions and uniform resource bounds |
| 7. Scope and conclusion | G. Model extensions and open questions; H. Illustrations and numerical evidence |

## Historical editions

The following are earlier versions, not the current V22-R5 manuscript.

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

The [frozen Gate 3 source](submission/v20-gate3-activity-recovery/main.tex) and the [English Gate 4 revision](submission/v20-gate4-siam-review/README.md) serve different purposes. Use the latter for the historical V20 paper and the former to reproduce the November audits. Use the current V22-R5 source and review PDF build for the latest manuscript. The [Lean proofs](formal/README.md) cover selected earlier results under their recorded hypotheses. The current V22-R5 manuscript is **not Lean-formalized** as a whole.

## Citation and rights

Cite Siyuan Ye, *When Can Markets Crash Without News?*, V22-R5, 14 December 2026, [fixed manuscript source](https://github.com/Siyuan-chat/market-crash-reachability/commit/85df7f0effafc44f0b78b60ce6a8269bb2fe1e24). See [version identities](docs/VERSIONS.md) for historical citations. The [V14-R1 PDF](submission/v14-turnover-dissipation/manuscript.pdf) has its own [manuscript-build.json](submission/v14-turnover-dissipation/manuscript-build.json). The [V14 deposit](https://doi.org/10.5281/zenodo.23478787) and [software citation](CITATION.cff) identify historical snapshots. R5 has no separate archival DOI or journal acceptance.

The [MIT license](LICENSE) covers the software. See [NOTICE.md](NOTICE.md) for manuscripts, figures, data and third-party materials. [Report a correction](CONTRIBUTING.md).
