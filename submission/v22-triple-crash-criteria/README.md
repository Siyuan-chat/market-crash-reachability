# V22 — When Can Markets Crash Without News?

Working source revision, 14 December 2026. Main title only, as requested by the author. Frozen mathematical baseline: [V21 commit 389f282a46bef2b1e03bb787b65bc92e29b7a822](https://github.com/Siyuan-chat/market-crash-reachability/commit/389f282a46bef2b1e03bb787b65bc92e29b7a822). The V21 directory and earlier evidence remain unchanged.

The three criteria now organize the paper: structural exclusion (general impact–recovery barriers and collective obstructions); resource feasibility (recovery-adjusted sale integrals, closed-ledger kernel bound and critical turnover infimum); path realization (exact nonlinear kernel, uniform signed-area expansion and chronological reversal). All original labeled results and all original proof blocks are retained; see SOURCE_AUDIT.json and check_v22.py. The new source is a mathematical working revision, not an externally peer-reviewed or formally verified result. The existing interval witness retains its original scope; no new interval certificate or equilibrium prediction is asserted.

Files: main.tex, structural_criterion.tex, resource_criterion.tex, path_criterion.tex, unified_criteria.tex, criteria_figures.tex, paired_limits.tex and resource_extensions.tex. The paired-limit construction is unchanged; resource_extensions.tex retains all theorem statements and proofs with a subsection heading. The figures and bibliography from the immutable V20 archive are shared; new analytical figures use PGFPlots.

## Build and checks

From the repository root run `python scripts/check_v21_analytic.py` and `python submission/v22-triple-crash-criteria/check_v22.py`. The new script checks preserved statements/proofs, labels, citations and exact rational path-area identities, and supplements the proofs with deterministic numerical ODE tests. To build, from this directory:

```sh
unzip -j ../../third_party/siam/siamonline_250211_complete.zip siamonline250211.cls siamplain.bst -d .
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

TeX Live needs the SIAM dependencies and texlive-pictures for PGFPlots. Source checks are not a compiled-PDF or page-render acceptance. Compilation and visual inspection must be reported separately. Open reachability intervals and exact resource optima remain open.

See [VALIDATION.md](VALIDATION.md) for checks actually performed and outstanding acceptance gates.
