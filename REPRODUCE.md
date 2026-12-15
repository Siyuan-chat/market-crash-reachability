# Reproduce the frozen preprint

[PDF](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Results and evidence](docs/RESULTS_AND_EVIDENCE.md) · [Historical checkouts](docs/VERSIONS.md)

## Verify the inputs

To obtain the dated snapshot in a new directory, run

~~~sh
git clone --branch frozen-2026-12-14 --depth 1 https://github.com/Siyuan-chat/market-crash-reachability.git preprint
cd preprint
~~~

Use Python 3.11 with assertions enabled. The following commands use only the standard library.

~~~sh
python checks/freeze.py
python checks/manuscript.py
python checks/construction.py
python checks/rolling.py
~~~

The [manifest](SHA256SUMS) fixes the distributed PDF, six figures, TeX, SIAM archive, proof sources, toolchain, dependency lock and check programs. The manuscript checks cover labels, citations, exact arithmetic, graph examples, flow computations, hybrid recovery and residual budgets. The construction checks verify explicit inequalities used in the analytic existence proofs. The rational rolling-band checker writes `independent_c1_certificate.json` in the working directory. See the [evidence map](docs/RESULTS_AND_EVIDENCE.md) for the scope of each calculation.

For a second interval implementation, use a fresh virtual environment in this checkout with Python 3.11 and run

~~~sh
python -m pip install mpmath==1.3.0
python video/witness.py
~~~

[The wrapper](video/witness.py) verifies the original checker’s hash, runs a copy under `video/build/` and regenerates `video/support/rolling_limits.json`. In this schedule and in the separate analytic construction, five of ten assets close at the lower limit in both sessions.

## Typeset the paper

Install pdfLaTeX, BibTeX and the usual TeX Live science, pictures, fonts and LaTeX extra packages. Run `python checks/typeset.py`. This checks the [SIAM distribution](third_party/siam/README.md), builds inside a temporary directory and saves `build/rebuilt.pdf`. Bibliography entries are embedded. Cross-references must resolve. Fonts and PDF metadata may vary by distribution. Use the [frozen PDF](paper/paper.pdf) for citation.

## Check the proofs

Follow the [Lean build and audit](formal/README.md#rebuild). The project uses only the frozen edition. Its scope table lists the assumptions and conclusions separately.

## Build the current website and films

Keep the dated checkout above for reproducing the paper. Use a separate checkout of the current presentation branch for the website and section films. Run each guide’s commands from that checkout and use its documented dependencies.

- [Website build and tests](site/README.md) cover the interactive examples, reading pages and media links.
- [Overview production](video/README.md) covers the original film, narration, captions and model calculations.
- [Section films](video/series/README.md) cover the prologue and §§1–8. The [episode manifest](video/series/manifest.json) connects the films to the [source records](video/series/references.json).

[Research status](docs/STATUS.md) · [Report a discrepancy](CONTRIBUTING.md)
