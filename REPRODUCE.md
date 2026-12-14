# Reproduce the paper and its checks

## Final English preprint (V22-R7 Final)

[Final complete TeX](submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex) · [Modular manuscript](submission/v22-triple-crash-criteria/main.tex) · [Build details](submission/v22-triple-crash-criteria/README.md) · [Final validation record](submission/v22-triple-crash-criteria/VALIDATION.md)

Use Python 3.11 with assertions enabled. Reproduce the exact frozen checkout before compiling or running the current mathematical checks:

~~~sh
git clone https://github.com/Siyuan-chat/market-crash-reachability.git
cd market-crash-reachability
git checkout a9b27af71915f45b50e228c7e10b52062f1444c1
sha256sum -c release/SHA256SUMS_V22_R7_FINAL
python scripts/check_v21_analytic.py
python submission/v22-triple-crash-criteria/check_v22.py
~~~

Install pdfLaTeX, BibTeX, unzip, and TeX Live dependencies (including the mathrsfs, RSFS fonts, mathematics and PGFPlots packages). The frozen manuscript uses the script alphabet. Preload mathrsfs on each pass as the [build workflow](.github/workflows/v22-r7-final-pdf.yml) does. From the repository root, run

~~~sh
cd submission/v22-triple-crash-criteria
unzip -jo ../../third_party/siam/siamonline_250211_complete.zip siamonline250211.cls siamplain.bst -d .
pdflatex -interaction=nonstopmode -no-shell-escape -halt-on-error -jobname=main '\RequirePackage{mathrsfs}\input{main.tex}'
bibtex main
pdflatex -interaction=nonstopmode -no-shell-escape -halt-on-error -jobname=main '\RequirePackage{mathrsfs}\input{main.tex}'
pdflatex -interaction=nonstopmode -no-shell-escape -halt-on-error -jobname=main '\RequirePackage{mathrsfs}\input{main.tex}'
~~~

Repeat the final pass if cross-reference labels change. The output is main.pdf. The complete single-file TeX is provided for reading and review; the modular source is the reproducible build entry point and uses the retained figures, bibliography and SIAM class. PDF metadata may differ across builds. See the [final CI build](https://github.com/Siyuan-chat/market-crash-reachability/actions/runs/49323398475) and [source audit](submission/v22-triple-crash-criteria/SOURCE_AUDIT_R7_FINAL.json) for build and verification scope. Automated regressions supplement the mathematical proofs; the numerical tests are not a formal certification of every result.

The [film build](video/README.md) and [website build](site/README.md) use the current main checkout. To check reader-facing updates against their own versioned checksums, run

~~~sh
python scripts/check_revision_hashes.py
python scripts/check_documentation.py
~~~

## Historical editions

The remainder of this guide concerns previous manuscripts. Select the corresponding immutable source in the [version archive](docs/VERSIONS.md) before reproducing older results.

## V21 analytical reachability revision

Use the [historical source and build instructions](submission/v21-analytical-reachability/README.md). From the repository root run:

```sh
python scripts/check_v21_analytic.py
```

This is an exact-rational check of explicit comparison constants; the general-N construction, sequential approximation and inventory classification are mathematical proofs in the source. The V20 rendered files and verification procedures below refer to the historical edition, not V21.

Choose the [edition](docs/VERSIONS.md) first. Run the commands from a Git checkout at the repository root. Use Python 3.11 with assertions enabled.

## V20 Gate 4 English manuscript

[PDF](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) · [Word](submission/v20-gate4-siam-review/V20_EN_SIAM_Review.docx?raw=1) · [TeX bundle](submission/v20-gate4-siam-review/V20_EN_SIAM_Review_Source.zip?raw=1)

1. Run `python scripts/check_v20_review.py` to check the manuscript digests, embedded assets, SIAM distribution, baseline labels and Word equation numbering. This uses the Python standard library.
2. Follow the [source bundle instructions](submission/v20-gate4-siam-review/README.md) in a clean directory. Use pdfLaTeX, BibTeX, then pdfLaTeX twice. The supplied PDF has 35 pages. Rebuilds can differ in metadata.
3. For an integrity check across versions, run `python scripts/check_revision_hashes.py`. Run `python scripts/check_documentation.py` to validate the reading paths and local Markdown links.

## V20 mathematics and frozen source

Use a clean checkout. The rational-grid script writes `research/v19-activity-recovery/independent_c1_certificate.json`. These scripts leave the English review files unchanged.

```sh
python research/v20-gate3/check_gate3_draft.py
python research/v20-gate3/check_scientific_coverage.py
python research/v20-gate3/audit_bibliography.py --strict-original
python research/v20-gate3/audit_two_asset_finite_witness.py
python research/v20-gate3/audit_rolling_rate_bracket.py
python research/v19-activity-recovery/certify_gate2_explicit.py
python research/v19-activity-recovery/verify_c1_independent_rational.py
python research/v20-gate4/package_frozen_sources.py
```

The first three scripts check the frozen Gate 3 inputs, coverage and bibliography. The next two check specific inequalities. The V19 scripts verify explicit bounds for Constructions I and II and perform the rational-grid check of III. The [first interval implementation](https://github.com/Siyuan-chat/market-crash-reachability/blob/c6776fc05221fdb3e591ecf4dff841d0bc303966/verification/activity_driven/certify_five_targets.py) remains at its archived commit. The final command creates a separate input snapshot in `build/v20-gate4-source-freeze/`.

See the [research guide](research/README.md) and [evidence matrix](docs/RESULTS_AND_EVIDENCE.md) for the limits of these checks.

## Earlier models and software

The sections below concern historical editions. Use a separate checkout for generated data and build output. The [technical guide](docs/REPRODUCIBILITY.md) records the original software environment and comparison procedures.

### 1. Python environment and original regression

Use **Python 3.11** for the CI acceptance environment and create a virtual environment:

```bash
python -m venv .venv
# Activate .venv for your shell
python -m pip install .
python scripts/check_revision_hashes.py
python scripts/run_checks.py quick
```

`check_revision_hashes.py` verifies the frozen original SHA-256 manifest plus the explicitly versioned **working-file overlay**. The original baseline manifest must never be rewritten to disguise a revision.

### 2. Verify the V16 construction

```sh
python scripts/check_v16_three_constructions.py
python verification/two_day_25pct_five_assets.py
python verification/audit_two_day_25pct.py
```

See the [V16 certificate](docs/TWO_DAY_25PCT_FIVE_TARGET_CERTIFICATE.md) for the schedule used by that model.

### 3. Verify the V14-R1 manuscript and benchmarks

```bash
python scripts/check_v14_resource_bound.py
python verification/twin_ten_asset_benchmarks.py --check
python verification/loss_breadth/verify_all.py
python scripts/check_documentation.py
```

| Command | What it establishes |
|---|---|
| `check_v14_resource_bound.py` | Editorial and source consistency, selected algebraic/numerical sanity checks and preservation of historical mathematical statements; **not** a formal theorem prover |
| `twin_ten_asset_benchmarks.py --check` | A1/A2 analytic-primitive numerical reconstruction and individual terminal-dollar ledger residual checks; **double precision**, not interval certification |
| `loss_breadth/verify_all.py` | Prescribed B-series rational controls and **internally outward-rounded** interval checks; run with Python assertions enabled |
| `check_documentation.py` | Local links, reproduction command paths and version/documentation consistency |

An optional independent SciPy/NumPy consistency check is `python verification/loss_breadth/verify_all.py --audit`. It is a floating-point cross-check, not a second rigorous interval proof.

### 4. Rebuild the historical V14-R1 PDF

Install pdfLaTeX, BibTeX, the packages requested by the source, and the preserved SIAM class distribution. Then run:

```bash
python scripts/build_v14_resource_bound.py
```

Generated output: `build/v14-turnover-dissipation/main.pdf` with build logs and summary. The published repository [`manuscript.pdf`](submission/v14-turnover-dissipation/manuscript.pdf) is maintained by a validated GitHub Actions workflow and includes a sibling [`manuscript-build.json`](submission/v14-turnover-dissipation/manuscript-build.json) linking PDF SHA-256 to the exact source commit. A local compile does **not** automatically rewrite the published GitHub file.

### 5. Original full certificate and Lean formalization

The original large interval certificate (80,000 steps, outward rounding) is separate from the newer B-series control package:

```bash
python scripts/run_checks.py full
```

For the original **16 result families** formalized in Lean 4 (not the V14 additions or the working BV lemma), install the pinned toolchain and use:

```bash
cd formal/lean
lake exe cache get
lake build
cd ../..
python formal/check_proof_integrity.py
```

[Original-result scope](formal/README.md) · [Full reproduction instructions](docs/REPRODUCIBILITY.md) · [Current repository layout](docs/REPOSITORY_STRUCTURE.md). A completed command verifies only its declared evidence scope, not independent external review or journal acceptance.
