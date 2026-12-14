# Checksums and archived evidence

For current readers, the [project and film manifest](SHA256SUMS_V22_R7_SITE) applies last. It covers the public entry points, including the current paper citation. The [original software citation](CITATION-software.cff) retains the archived V13 preference. The [PDF build record](../submission/v22-triple-crash-criteria/V22_R7_Final_PDF_BUILD.txt) binds the PDF to its fixed source. The [film verification](../video/verification.json) lists hashes for its assets.

For the final source edition use [V22 R7 Final](SHA256SUMS_V22_R7_FINAL), followed by the [final reader-navigation overlay](SHA256SUMS_V22_R7_FINAL_READER), over [V22 source R7](SHA256SUMS_V22_SOURCE_R7), over [V22 source R6](SHA256SUMS_V22_SOURCE_R6) over the prior [V22 source R5](SHA256SUMS_V22_SOURCE_R5) and [R5 reader-navigation overlay](SHA256SUMS_V22_R5_READER_R1). Historical manifests remain unchanged. [V22 source R4](SHA256SUMS_V22_SOURCE_R4) remains an unchanged historical manifest. [V22 source R3](SHA256SUMS_V22_SOURCE_R3) remains an unchanged historical manifest. [V22 source R2](SHA256SUMS_V22_SOURCE_R2) remains an unchanged historical manifest. [V22 source R1](SHA256SUMS_V22_SOURCE_R1) remains an unchanged historical manifest. [V21 source R1](SHA256SUMS_V21_SOURCE_R1) remains an unchanged historical manifest. The historical V20 rendering has its own [V20 file digests](../submission/v20-gate4-siam-review/SHA256SUMS). The [download folder](../submission/v20-gate4-siam-review/README.md) explains which source files reproduce its PDF.

## Verifying a checkout

Run `python scripts/check_revision_hashes.py` from the repository root. The checker keeps the original records and applies later changes only at named paths.

| Record | Scope |
|---|---|
| [SHA256SUMS](SHA256SUMS) | Original frozen files |
| [V14-R1](SHA256SUMS_V14_R1) | Historical working revision |
| [Lean imports](SHA256SUMS_LEAN_IMPORT_PRUNE) | Eight imports in the formal entry point |
| [V20 editorial R1](SHA256SUMS_V20_EDITORIAL_R1) | Earlier manuscript navigation and integrity scripts |
| [V20 Lean workflow](SHA256SUMS_V20_LEAN_WORKFLOW_R1) | Runner installation fix confined to the Lean workflow |
| [V20 editorial R2](SHA256SUMS_V20_EDITORIAL_R2) | Historical V20 navigation and download checks |
| [V21 source R1](SHA256SUMS_V21_SOURCE_R1) | V21 source, explicit arithmetic checks and narrowly scoped updated guides/checkers |
| [V22 source R1](SHA256SUMS_V22_SOURCE_R1) | V22-R1 source and checks plus narrowly scoped navigation/validation updates |
| [V22 source R2](SHA256SUMS_V22_SOURCE_R2) | R2 variational and hybrid results, source audit, regression and navigation updates |
| [V22 source R3](SHA256SUMS_V22_SOURCE_R3) | Consolidated preprint, explicit graph corrections, economic interpretation, review response, audit and navigation updates |
| [V22 source R4](SHA256SUMS_V22_SOURCE_R4) | Conditional crash-distance section, residual-budget certificates, tests, audit and navigation updates |
| [V22 source R5](SHA256SUMS_V22_SOURCE_R5) | Concise main argument, thematic appendices, preservation audit, layout checks and navigation updates |
| [V22 R5 reader R1](SHA256SUMS_V22_R5_READER_R1) | Reader-facing repository homepage and two integrity/navigation files only |
| [V22 source R6](SHA256SUMS_V22_SOURCE_R6) | Integrated scientific review revision, full TeX export, tests and verification records |
| [V22 source R7](SHA256SUMS_V22_SOURCE_R7) | Review polish, sharper distance illustration, source audit and full TeX |
| [V22 R7 Final](SHA256SUMS_V22_R7_FINAL) | Author-frozen manuscript, final full TeX, audit and final navigation |
| [V22 R7 Final reader](SHA256SUMS_V22_R7_FINAL_READER) | Public homepage, version archive, reproduction guide and navigation/integrity checks; scientific source unchanged |

The [validation directory](validation) stores evidence for earlier runs. For example, the [PDF build summary](validation/pdf_build_summary.json) describes an earlier build. Use [version-specific reproduction instructions](../REPRODUCE.md) before comparing it to a fresh run.

The [software citation](../CITATION.cff) retains the version of the archived software. The [citation guide](../docs/VERSIONS.md) separates that archive from the paper editions.
