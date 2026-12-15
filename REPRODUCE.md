# Reproduce the final manuscript

**R03 · 16 December 2026** · [Paper](paper/paper.pdf) · [Notation guide](paper/guide.pdf) · [Source package](paper/source.zip?raw=true) · [Results and evidence](docs/RESULTS_AND_EVIDENCE.md)

Run the commands below from the repository root with Python 3.11 and assertions enabled. If you downloaded only the source package, follow the [standalone build instructions](paper/README.md) inside it. The repository also contains the release checks, Lean project, website and films.

## Check the release and calculations

The first four commands use the Python standard library.

~~~sh
python checks/release.py
python paper/verify_manuscript.py
python paper/verify_global_constructions.py
python paper/verify_rolling.py
~~~

The release check compares the distributed files with [SHA256SUMS](SHA256SUMS). The manuscript checks cover cross-references, citations, area and turnover calculations, recovery clocks and remaining budgets. The global construction checks evaluate inequalities used in Constructions I and II.

The rolling-band check uses rational interval arithmetic and writes `independent_c1_certificate.json` in the working directory. For a second calculation, install mpmath in a Python 3.11 virtual environment and run the following commands.

~~~sh
python -m pip install mpmath==1.3.0
python paper/certify_five_targets.py
~~~

This writes `paper/five_target_certificate.json`. Both programs check the same five-target schedule in [Theorem S2.1](paper/supplement.tex#L371-L421). [Construction III](paper/paper.tex#L1392-L1448) gives a separate analytical proof using disjoint pairs.

## Typeset both PDFs

Use a TeX distribution with pdfLaTeX, BibTeX, Latin Modern, TikZ and PGFPlots 1.18. The six external figures are included.

~~~sh
python checks/typeset.py
~~~

The outputs are `build/rebuilt.pdf` and `build/guide.pdf`. The [main file](paper/paper.tex) includes the [supplement](paper/supplement.tex) and uses [references.bib](paper/references.bib). The [source guide](paper/README.md) also explains how to regenerate the numerical figures. PDF metadata and font files can vary between TeX distributions.

## Build and audit the Lean proofs

With elan available, run this block from the repository root.

~~~sh
cd formal
lake exe cache get
lake build
lake env python ../checks/lean.py
~~~

The project pins Lean 4.19.0 and its [Mathlib dependencies](formal/lake-manifest.json). The [module guide](formal/README.md) lists the hypotheses for 58 named results, including supporting lemmas. Compare the output with the [axiom report](formal/axioms.txt).

## Build the website and films

Use each guide’s dependencies and working directory.

- [Website build and tests](site/README.md) cover the experiments, reading pages and media links.
- [Overview film](video/README.md) covers the narration, captions and model calculations.
- [Section films](video/series/README.md) cover the prologue and §§1–8. The [episode list](video/series/manifest.json) connects the films with the [source records](video/series/references.json).

[Research status](docs/STATUS.md) · [Report a discrepancy](CONTRIBUTING.md)
