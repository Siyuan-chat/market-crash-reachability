# Repository structure and file policy

[Project homepage](https://siyuan-chat.github.io/market-crash-reachability/) · [Documentation index](README.md) · [Version index](VERSIONS.md) · [Research status](STATUS.md)

The **V22-R7 Final** English preprint lives in [submission/v22-triple-crash-criteria](../submission/v22-triple-crash-criteria/README.md). The top-level [paper](../paper/main.tex) directory contains the original V12 manuscript.

## What to open first

| Task | Entry point | What to match |
|---|---|---|
| Read V22-R7 Final | [PDF](https://github.com/Siyuan-chat/market-crash-reachability/blob/main/submission/v22-triple-crash-criteria/V22_R7_Final.pdf) · [Complete TeX](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex) · [Modular source](../submission/v22-triple-crash-criteria/main.tex) | Final English text of 14 December 2026 |
| Visit the project site | [Homepage](https://siyuan-chat.github.io/market-crash-reachability/) · [Build instructions](../site/README.md) | The interactive prices use the film's numerical solver. |
| Follow the film | [Video and captions](../video/README.md) · [Derivations](../video/Derivations.md) | Scene times and mathematical assumptions |
| Reproduce a result | [Commands](../REPRODUCE.md) · [Evidence matrix](RESULTS_AND_EVIDENCE.md) | Model, control class, parameters and verification method |
| Cite an edition | [Citation guide](VERSIONS.md) · [Current citation](../CITATION.cff) | Commit and file digest, or the exact archive DOI |
| Find the [V20 review](../submission/v20-gate4-siam-review/README.md) | [PDF](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) · [Word](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1) · [LaTeX](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1) | Historical review date, section and equation numbers |
| Read the November review | [Research timeline](../research/README.md) · [43 questions](../research/v20-gate3/GATE3_43_ITEM_CONTENT_REGISTER.csv) | Frozen Gate 3 source and audit date |

## Directory map

### Papers and review history

| Folder | Contents |
|---|---|
| [submission](../submission/README.md) | V22-R7 Final and earlier English manuscripts, with their source files and validation records |
| [video](../video/README.md) | Film, captions, narration, scene files and derivations based on V22-R7 Final |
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

The [final source manifest](../release/SHA256SUMS_V22_R7_FINAL) applies to the [frozen checkout](https://github.com/Siyuan-chat/market-crash-reachability/tree/a9b27af71915f45b50e228c7e10b52062f1444c1). The [manifest guide](../release/README.md) explains how to check later documentation revisions.

The V20 package has its own [checksums](../submission/v20-gate4-siam-review/SHA256SUMS). The [V14-R1 build record](../submission/v14-turnover-dissipation/manuscript-build.json) belongs to its sibling PDF. For the original software version and historical preferred paper, see the [archived citation file](../release/CITATION-software.cff).

## Maintenance rules

- Keep archived paths, frozen sources and historical checksums stable. Published links, TeX includes, scripts and certificates depend on them.
- Give each new edition a versioned folder. Keep temporary TeX output and generated test logs in an ignored build directory.
- Check documentation links, manuscript downloads and revision digests after changing public entry points. Follow the [contribution guide](../CONTRIBUTING.md) for evidence requirements.
- See [LICENSE](../LICENSE) and [NOTICE.md](../NOTICE.md) for software and research rights. GitHub publication does not assign an archival DOI.
