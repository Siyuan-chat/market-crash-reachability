# V22-R2 — When Can Markets Crash Without News?

Final mathematical-strengthening working revision, 14 December 2026. The [R1 baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/45334b6135edd574699fb80f8f6df18ed8eaae47) remains available. The original V22 source is preserved at [e25efc941a6767ddda16d672b48b50edf23ac027](https://github.com/Siyuan-chat/market-crash-reachability/commit/e25efc941a6767ddda16d672b48b50edf23ac027). Main title only, as requested by the author. Frozen mathematical baseline: [V21 commit 389f282a46bef2b1e03bb787b65bc92e29b7a822](https://github.com/Siyuan-chat/market-crash-reachability/commit/389f282a46bef2b1e03bb787b65bc92e29b7a822). The V21 directory and earlier evidence remain unchanged.

The three criteria now organize the paper: structural exclusion (general impact–recovery barriers and collective obstructions); resource feasibility (recovery-adjusted sale integrals, closed-ledger kernel bound and critical turnover infimum); path realization (exact nonlinear kernel, uniform signed-area expansion and chronological reversal). All original V22 labels and proof blocks are retained; the unified-criteria statement has one clarifying sentence. All R1 statement and proof blocks remain verbatim. See [original source audit](SOURCE_AUDIT.json), [R1 source audit](SOURCE_AUDIT_R1.json), [R2 source audit](SOURCE_AUDIT_R2.json) and [regressions](check_v22.py). The new source is a mathematical working revision, not an externally peer-reviewed or formally verified result. The existing interval witness retains its original scope; no new interval certificate or equilibrium prediction is asserted.

Files: main.tex, structural_criterion.tex, resource_criterion.tex, path_criterion.tex, unified_criteria.tex, criteria_figures.tex, paired_limits.tex, resource_extensions.tex, sharp_critical_turnover.tex and hybrid_recovery.tex. The paired-limit construction is unchanged; resource_extensions.tex retains all theorem statements and proofs with a subsection heading. The figures and bibliography from the immutable V20 archive are shared; new analytical figures use PGFPlots.

## R2 mathematical strengthening

- Exact small-target critical-turnover asymptotics, including an O(delta) remainder, by compact optimization of a dimensionless graph-only signed-area capacity.
- Capacity positivity characterized for arbitrary coverage, equal sequential and relaxed suprema, certified finite-dimensional ordered approximation, exact component factorization for full coverage and rigorous three-node graph brackets.
- Hybrid calendar-time recovery: a uniform quadratic aggregate bound, explicit schedule-dependent expansion, sufficient persistence margin, and persistence for every fixed finite calendar-time recovery coefficient on triangle-covered graphs under fixed positive resource caps.
- No claim that the variational constant is evaluated in closed form on arbitrary connected graphs, or that local hybrid results extend to the large-loss constructions.

## R1 review-response mathematical additions

- Explicit componentwise finite-activity remainder and two-sided terminal crisis enclosure; no full ODE integration is needed inside the stated activity neighborhood.
- A ten-transfer construction on a two-edge path, extended to any bidirectional graph with components of size at least three; a sharp local component criterion under elasticity at least one.
- Critical turnover of order the square root of small full-coverage loss targets, under the stated positive-resource and no-binding-session hypotheses.
- Resource divergence at simple and degenerate scalar floors, and an initial-share-holdings formulation of the sharp ten-asset exponent threshold.
- Additional literature in references_r1.bib and a clarified distinction between mathematical reachability and empirical prediction.

The results do not give a global exact turnover optimum, a general prediction rule, or a classification for every fixed recovery coefficient. Existing numerical witnesses are retained, not recertified.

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
