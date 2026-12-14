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

The [manifest](SHA256SUMS) fixes the distributed PDF, six figures, TeX, SIAM archive, proof sources, toolchain, dependency lock and check programs. The manuscript checks cover labels, citations, exact arithmetic, graph examples, flow computations, hybrid recovery and residual budgets. The construction checks verify explicit inequalities. The rational rolling-band checker writes `independent_c1_certificate.json` in the working directory. To run the second implementation, install `mpmath==1.3.0` and run `python video/witness.py`.

## Typeset the paper

Install pdfLaTeX, BibTeX and the usual TeX Live science, pictures, fonts and LaTeX extra packages. Run `python checks/typeset.py`. This checks the [SIAM distribution](third_party/siam/README.md), builds inside a temporary directory and saves `build/rebuilt.pdf`. Bibliography entries are embedded. Cross-references must resolve. Fonts and PDF metadata may vary by distribution. Use the [frozen PDF](paper/paper.pdf) for citation.

## Check the proofs

Follow the [Lean build and audit](formal/README.md#rebuild). The project uses only the frozen edition. Its scope table lists the assumptions and conclusions separately.

## Explore the examples

The [interactive site](site/README.md) recomputes model trajectories and verifies the distributed assets. The [film guide](video/README.md) covers the illustration, sound, captions and rendering tools.
