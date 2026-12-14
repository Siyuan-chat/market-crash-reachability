# Build and check commands

Run commands from the repository root. Use [Reproduce](../REPRODUCE.md) for prerequisites and [Versions](../docs/VERSIONS.md) to identify the paper first.

| Target | Starting command | Coverage |
|---|---|---|
| V22-R7 Final | `python submission/v22-triple-crash-criteria/check_v22.py` | Source checks, exact identities, area expansion and remaining-budget regressions |
| V20 review files | `python scripts/check_v20_review.py` | File digests, TeX source package, Word content structure and frozen inputs |
| Repository navigation | `python scripts/check_documentation.py` | Local Markdown links, version indicators and historical citation identities |
| Repository integrity | `python scripts/check_revision_hashes.py` | Baseline digests and permitted version-specific changes |
| V20 scientific baseline | `python research/v20-gate3/check_scientific_coverage.py` | Gate 3 register, proof environments and sources |
| V16 | `python scripts/check_v16_three_constructions.py` | Earlier construction manuscript and citations |
| V14-R1 | `python scripts/check_v14_resource_bound.py` | Earlier analytical manuscript |
| Original baseline | `python scripts/run_checks.py quick` | Six numerical, symbolic and certificate-consistency regressions |

## Build the right edition

- **V20 Gate 4** uses the [source package and instructions](../submission/v20-gate4-siam-review/README.md). The [Gate 3 builder](../research/v20-gate3/build_siam_v20.py) targets the earlier frozen input.
- **Historical builders** remain available for [V16](build_v16_three_constructions.py), [V15](build_v15_three_constructions.py), [V14-R1](build_v14_resource_bound.py), [V13](build_v13_revision.py), [SIAM](build_siam_submission.py), the [original paper and supplement](build_papers.py) and [translations](build_translations.py).
- **Numerical work** has its own [verification index](../verification/README.md). The [formal project](../formal/README.md) uses a separately pinned toolchain.
