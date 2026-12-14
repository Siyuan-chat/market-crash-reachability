# Research records

[V22-R7 Final](../submission/v22-triple-crash-criteria/V22_R7_Final.pdf) · [Results and evidence](../docs/RESULTS_AND_EVIDENCE.md) · [Commands](../REPRODUCE.md)

The [final manuscript](../submission/v22-triple-crash-criteria/main.tex) and [validation record](../submission/v22-triple-crash-criteria/VALIDATION.md) incorporate later results on trading-path area, turnover and remaining resources. The [version guide](../docs/VERSIONS.md) traces the steps from V20 through V22.

Read the stages below in reverse chronological order to trace the English text to its scientific inputs. Each dated note describes its own stage.

## V20 Gate 4 — English review and bilingual inputs

- **14 December.** The [English review edition](../submission/v20-gate4-siam-review/README.md) contains the 35-page PDF, editable Word manuscript, LaTeX project and file checksums.
- **12 November.** [English](v20-gate3/gate4/review_source_2026-11-12/English_Full_Review_Source_SIAM_Aligned_v20.md) and [中文](v20-gate3/gate4/review_source_2026-11-12/Chinese_Full_Review_Source_SIAM_Aligned_v20.md) are paired review sources. The [numbering crosswalk](v20-gate3/gate4/audit_2026-11-12/GATE4_131_LABEL_WORD_CROSSWALK.csv) maps 131 labels to that edition. Its Word paragraph indices and page numbers are historical.
- The [freeze script](v20-gate4/package_frozen_sources.py) packages the earlier Gate 3 inputs. The [compatibility review](v20-gate3/gate4/audit_2026-11-12/GATE4_RENDER_COMPATIBILITY_FOLLOWUP_2026-11-12_ZH.md) records the earlier Word checks.

## V20 Gate 3 — Scientific baseline

Start with the [frozen source](../submission/v20-gate3-activity-recovery/main.tex), [scope assessment](v20-gate3/GATE3_SCIENTIFIC_CONTENT_ACCEPTANCE_2026-11-10.md) and [proof review](v20-gate3/GATE3_SCIENTIFIC_SOURCE_PROOF_REVIEW_2026-11-10.md). The [register](v20-gate3/GATE3_43_ITEM_CONTENT_REGISTER.csv) tracks all 43 research questions. Seven include unresolved parts.

[Coverage checks](v20-gate3/check_scientific_coverage.py) · [Two-asset witness](v20-gate3/audit_two_asset_finite_witness.py) · [Rate bracket](v20-gate3/audit_rolling_rate_bracket.py) · [Bibliography](v20-gate3/audit_bibliography.py)

## V19 — Activity-driven recovery

| Topic | Argument and evidence |
|---|---|
| Starting assumptions | [Baseline freeze](v19-activity-recovery/GATE0_BASELINE_FREEZE_2026-11-05.md) · [Independent lemmas](v19-activity-recovery/GATE1_INDEPENDENT_LEMMAS_2026-11-05.md) |
| Constructions I and II | [Halving](v19-activity-recovery/GATE2_CONSTRUCTION_I_ANALYTIC_EXISTENCE_ZH.md) · [Nine-target bounds](v19-activity-recovery/GATE2_CONSTRUCTION_II_UNIFORM_THEOREM_ZH.md) · [Rational inequalities](v19-activity-recovery/certify_gate2_explicit.py) |
| Construction III | [First interval program at its archived commit](https://github.com/Siyuan-chat/market-crash-reachability/blob/c6776fc05221fdb3e591ecf4dff841d0bc303966/verification/activity_driven/certify_five_targets.py) · [Rational-grid program](v19-activity-recovery/verify_c1_independent_rational.py) · [Method report](v19-activity-recovery/GATE2_III_SECOND_INTERVAL_METHOD_REPORT.md) |

The [earlier V16 certificate](../docs/TWO_DAY_25PCT_FIVE_TARGET_CERTIFICATE.md) uses different dynamics. Use the version-specific schedule when comparing rates.
