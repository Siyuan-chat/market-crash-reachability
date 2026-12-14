# Checksums and archived evidence

For the current manuscript use [V20 file digests](../submission/v20-gate4-siam-review/SHA256SUMS). The [download folder](../submission/v20-gate4-siam-review/README.md) explains which source files reproduce its PDF.

## Verifying a checkout

Run `python scripts/check_revision_hashes.py` from the repository root. The checker keeps the original records and applies later changes only at named paths.

| Record | Scope |
|---|---|
| [SHA256SUMS](SHA256SUMS) | Original frozen files |
| [V14-R1](SHA256SUMS_V14_R1) | Historical working revision |
| [Lean imports](SHA256SUMS_LEAN_IMPORT_PRUNE) | Eight imports in the formal entry point |
| [V20 editorial R1](SHA256SUMS_V20_EDITORIAL_R1) | Earlier manuscript navigation and integrity scripts |
| [V20 Lean workflow](SHA256SUMS_V20_LEAN_WORKFLOW_R1) | Runner installation fix confined to the Lean workflow |
| [V20 editorial R2](SHA256SUMS_V20_EDITORIAL_R2) | Current navigation, download checks and their validation scripts |

The [validation directory](validation) stores evidence for earlier runs. For example, the [PDF build summary](validation/pdf_build_summary.json) describes an earlier build. Use [version-specific reproduction instructions](../REPRODUCE.md) before comparing it to a fresh run.

The [software citation](../CITATION.cff) retains the version of the archived software. The [citation guide](../docs/VERSIONS.md) separates that archive from the paper editions.
