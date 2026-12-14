# When Can Markets Crash Without News?

**Siyuan Ye · V22-R4 · Conditional crash-distance preprint · 14 December 2026**

**Current mathematical manuscript:** [V22-R4 LaTeX source](submission/v22-triple-crash-criteria/main.tex) · [Build and scope](submission/v22-triple-crash-criteria/README.md) · [Validation](submission/v22-triple-crash-criteria/VALIDATION.md)

V22-R4 retains the consolidated R3 theory and extends initial-state critical turnover to a conditional reachability distance from an executed prefix. It gives an exact residual path condition, an upper loss envelope for a remaining turnover budget, and necessary residual resource bounds. The paper distinguishes formal admissibility under its effective price law from legal certification or a general order-book theorem. [Crash-distance section](submission/v22-triple-crash-criteria/crash_distance.tex) · [Response to critical review](submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R3.md). This is a working preprint source, not a journal submission; no newly verified R4 PDF is claimed.

## Historical V21 mathematical source

**Siyuan Ye · V21 · Analytical reachability revision · 14 December 2026**

**V21 mathematical manuscript:** [V21 LaTeX source](submission/v21-analytical-reachability/main.tex) · [Build and theorem scope](submission/v21-analytical-reachability/README.md) · [Analytical construction](submission/v21-analytical-reachability/paired_limits.tex) · [Resource classification](submission/v21-analytical-reachability/resource_extensions.tex)

V21 proves a scalable two-session lower-limit construction for floor(N/2) assets in any complete N-asset market, with exact dollar closure and per-asset gross sales and rate bounds independent of N. It also proves sequential approximation, a share-clock rate bound, and the sharp uniform-inventory exponent threshold p<1 for ten assets and 90% coverage at suitable recovery parameters. The source is retained; a new V21 PDF and Word file have not yet been built and verified. 

## Historical V20 rendered edition

Siyuan Ye · V20 · Gate 4 · English working manuscript · 14 December 2026

**[Read the PDF](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf)** · **[Download Word](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1)** · **[Download LaTeX](submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1)**

[Browse the source](submission/v20-gate4-siam-review/main.tex) · [Build instructions](submission/v20-gate4-siam-review/README.md) · [Checksums](submission/v20-gate4-siam-review/SHA256SUMS) · [Version history](docs/VERSIONS.md)

## Research question

Suppose every sale finances an equal purchase of another asset. At the end of trading, each asset has the same dollar value of purchases and sales. Can all prices still finish below their initial levels?

In V20, net dollar flow moves the price and **gross trading activity** drives recovery toward a fixed benchmark. When trading stops, prices stand still. The order of trades matters even if every dollar ledger closes. A round trip in dollars can change the number of shares held.

## V20 ten-asset examples and historical evidence

| Question | What the paper establishes | Where to look |
|---|---|---|
| Can all ten prices fall by half? | A construction achieves this under constant impact with a suitable recovery parameter. | Theorem 8.3 and Appendix C |
| Can nine prices approach zero? | For each fixed power exponent $0 \le p < 1$, one set of finite turnover and inventory bounds works across target severities. The bounds may depend on $p$. | Theorems 8.4–8.5 and Appendices C–D |
| Can the same five assets close at the lower limit twice? | With rolling ±25% bands, a rate-constrained path reaches both closes. The equal-weight geometric index loses more than 16%. The maximum number of such assets remains between five and nine. | Theorem 8.7 and Appendix E |

These are deterministic feasibility results. They do not estimate crash probabilities. The first two constructions have analytical proofs. Separate low-budget reconstructions are numerical examples. The third construction has two internal interval checks. The [evidence guide](docs/RESULTS_AND_EVIDENCE.md) explains the limits of each check.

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
```

The [frozen Gate 3 source](submission/v20-gate3-activity-recovery/main.tex) and the [English Gate 4 revision](submission/v20-gate4-siam-review/README.md) serve different purposes. Use the latter for the historical V20 paper and the former to reproduce the November audits. Use V22-R4 source for the current mathematical manuscript. The [Lean proofs](formal/README.md) cover selected earlier results under their recorded hypotheses. The V20 manuscript is **not Lean-formalized**.

## Citation and rights

For this working paper, cite Siyuan Ye, the full title, V20 Gate 4, the date and [manuscript commit](https://github.com/Siyuan-chat/market-crash-reachability/commit/e04a6381affe8c73731b14be7659fff9ddb2a861). The [V14-R1 PDF](submission/v14-turnover-dissipation/manuscript.pdf) has its own [manuscript-build.json](submission/v14-turnover-dissipation/manuscript-build.json). The [V14 deposit](https://doi.org/10.5281/zenodo.23478787) and [software citation](CITATION.cff) identify historical snapshots. V20 has no separate DOI in this repository.

The [MIT license](LICENSE) covers the software. See [NOTICE.md](NOTICE.md) for manuscripts, figures, data and third-party materials. [Report a correction](CONTRIBUTING.md).
