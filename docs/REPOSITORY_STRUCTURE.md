# Repository structure and file policy

[Current English review](../submission/v20-gate4-siam-review/README.md) · [Version index](VERSIONS.md) · [Research status](STATUS.md) · [Documentation index](README.md)

## What to open first

| Task | Entry point | What to match |
|---|---|---|
| Read or edit V20 | [PDF](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) · [Word](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1) · [LaTeX](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1) | Review date, section and equation numbers |
| Reproduce a result | [Commands](../REPRODUCE.md) · [Evidence matrix](RESULTS_AND_EVIDENCE.md) | Model, control class, parameters and verification method |
| Read the November review | [Research timeline](../research/README.md) · [43 questions](../research/v20-gate3/GATE3_43_ITEM_CONTENT_REGISTER.csv) | Frozen Gate 3 source and audit date |
| Cite an edition | [Citation guide](VERSIONS.md) · [Software record](../CITATION.cff) | Commit and file digest, or the exact archive DOI |

## Directory map

### Papers and review history

| Folder | Contents |
|---|---|
| [submission](../submission/README.md) | English manuscripts by edition. Gate 4 has the current downloads. Gate 3 retains the audited input. |
| [research](../research/README.md) | V19 derivations, V20 review records, bilingual review sources, audits and freeze tools |
| [paper](../paper/main.tex) and [supplementary](../supplementary/supplementary.tex) | Original V12 manuscript and supplement with their own figures |
| [translations](../translations/README.md) | Earlier Japanese and Simplified Chinese editions and glossary |
| [docs](README.md) | Guides, evidence maps, review decisions and dated validation reports |

### Checks, data and build tools

| Folder | Contents |
|---|---|
| [scripts](../scripts/README.md) | Documentation, integrity, regression and edition-specific build commands |
| [verification](../verification/README.md) | Prescribed paths, independent numerical comparisons and certificate routines |
| [data](../data) | [Original certificate](../data/certificates/final_interval_certificate.json), [fixtures](../data/fixtures) and [V14 twin benchmarks](../data/twin_ten_asset_benchmarks.json) |
| [formal](../formal/README.md) | Lean sources, declaration map, scope qualifications and axiom checks for original results |
| [release](../release/README.md) | Historical checksums, permitted revision records and archived validation outputs |
| [third_party](../third_party/siam/README.md) | Complete SIAM template and provenance, with separate redistribution terms |
| [GitHub workflows](../.github/workflows) | Tests and edition-specific builds. The workflow name and changed paths determine the target. |

## Version and release boundaries

The V20 package has its own [checksums](../submission/v20-gate4-siam-review/SHA256SUMS). The [V14-R1 build record](../submission/v14-turnover-dissipation/manuscript-build.json) belongs to its sibling PDF. For the original software version and historical preferred paper, see [CITATION.cff](../CITATION.cff).

## Maintenance rules

- Keep archived paths, frozen sources and historical checksums stable. Published links, TeX includes, scripts and certificates depend on them.
- Give each new edition a versioned folder. Keep temporary TeX output and generated test logs in an ignored build directory.
- Check documentation links, manuscript downloads and revision digests after changing public entry points. Follow the [contribution guide](../CONTRIBUTING.md) for evidence requirements.
- See [LICENSE](../LICENSE) and [NOTICE.md](../NOTICE.md) for software and research rights. GitHub publication does not assign an archival DOI.
