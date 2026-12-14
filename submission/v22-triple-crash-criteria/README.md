# V22-R7 Final — When Can Markets Crash Without News?

Reviewed theoretical preprint revision, 14 December 2026. The [R6 source baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/a58ec2eaff02ba3761521ca45f36dd786be307d6) is retained. The [R5 baseline and PDF provenance](https://github.com/Siyuan-chat/market-crash-reachability/commit/70edd333d90c857f69bab31d42b4fcece92b282a) remain available. The [R4 baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/737cbb2af60ef148100d3179675d28fbaee8381a) is retained. The [R3 baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/63dc578d0a95fcc197fd4e37df1328c74412d524) is retained. The [R2 baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/c9b06c29a620eccf329d4e8238ff790e213cd81f) is retained. No journal submission is intended. The [R1 baseline](https://github.com/Siyuan-chat/market-crash-reachability/commit/45334b6135edd574699fb80f8f6df18ed8eaae47) remains available. The original V22 source is preserved at [e25efc941a6767ddda16d672b48b50edf23ac027](https://github.com/Siyuan-chat/market-crash-reachability/commit/e25efc941a6767ddda16d672b48b50edf23ac027). Main title only, as requested by the author. Frozen mathematical baseline: [V21 commit 389f282a46bef2b1e03bb787b65bc92e29b7a822](https://github.com/Siyuan-chat/market-crash-reachability/commit/389f282a46bef2b1e03bb787b65bc92e29b7a822). The V21 directory and earlier evidence remain unchanged.

The three criteria now organize the paper: structural exclusion (general impact–recovery barriers and collective obstructions); resource feasibility (recovery-adjusted sale integrals, closed-ledger kernel bound and critical turnover infimum); path realization (exact nonlinear kernel, uniform signed-area expansion and chronological reversal). All original V22 labels and proof blocks are retained; the unified-criteria statement has one clarifying sentence. At R2 all R1 blocks were retained. R3 preserves all 65 R2 statements and 56 proofs, with four explicit graph-hypothesis corrections or clarifications in statement blocks. See [original source audit](SOURCE_AUDIT.json), [R1 source audit](SOURCE_AUDIT_R1.json), [R2 source audit](SOURCE_AUDIT_R2.json), [R3 source audit](SOURCE_AUDIT_R3.json), [R4 source audit](SOURCE_AUDIT_R4.json), [R5 source audit](SOURCE_AUDIT_R5.json), [R6 source audit](SOURCE_AUDIT_R6.json), [R7 source audit](SOURCE_AUDIT_R7.json), [review response](REVIEW_RESPONSE_R3.md) and [regressions](check_v22.py). The new source is a mathematical working revision, not an externally peer-reviewed or formally verified result. The existing interval witness retains its original scope; no new interval certificate or equilibrium prediction is asserted.

Files: main.tex, structural_criterion.tex, resource_criterion.tex, path_criterion.tex, unified_criteria.tex, criteria_figures.tex, paired_limits.tex, resource_extensions.tex, sharp_critical_turnover.tex, hybrid_recovery.tex, economic_scope.tex, heterogeneous_calendar.tex and appendix_r3.tex. The paired-limit mathematical statements and proofs are unchanged; resource_extensions.tex retains all theorem statements and proofs with a subsection heading. The figures and bibliography from the immutable V20 archive are shared; new analytical figures use PGFPlots.

## R7 Final: frozen manuscript

[Final complete TeX](V22_R7_Final_Full.tex) · [Final source audit](SOURCE_AUDIT_R7_FINAL.json) · [Fixed source](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1). The author accepted the final scientific text after the last review. All 71 mathematical statements and 61 proofs are unchanged from R7. Final changes are confined to prose, one unused label and appendix placeholders. Existing verification scripts retain checked immutable commit URLs. Final PDF build and page inspection are separate from the scientific freeze.

## R7: reviewed scientific argument

[Complete TeX for review](V22_R7_Full.tex) · [Response to review](REVIEW_RESPONSE_R7.md). R7 moves the full area expansion and variational turnover proofs, and both analytic diagnostic figures, to the main text. The distance example now combines the envelope-exclusion threshold with the resource lower bound and feasible-suffix upper bound. All 71 statements and 61 proofs remain, with documented editorial wording changes. No new R7 PDF is asserted.

## R6: integrated scientific argument

[Full TeX for review](V22_R6_Full.tex) · [Review response](REVIEW_RESPONSE_R6.md). The eight main sections include dissipative wealth and the benchmark share-round-trip restriction, path geometry, global bounds and constructions, capacity compactness and critical turnover, degenerate two-asset orders, hybrid recovery and state-dependent distance. The eight appendices retain all technical proofs and verification material. The source audit counts 71 statement blocks and 61 proof blocks. R6 is source-level; the R5 PDF is retained as a historical rendering. See the validation record for the exact scope of targeted checks.

## R5: concise main text and supporting appendices

Seven main sections retain the paired-dollar model and accounting identity, exact history and leading area law, existence and upper/resource bounds, the graph-only capacity and sharp local resource coefficient, the current-state distance with residual path and budget certificates, and scope. Eight thematic appendices contain full technical arguments. All 69 R4 statement blocks and 59 formal proof blocks are retained verbatim; 13 statements and one short proof remain in the main text. The expanded main-text source is 70.7% shorter. The previous appendix_r3.tex file is preserved as a historical module but is not included in the R5 build: its contents have been regrouped in appendix_r5.tex, together with the other supporting material. No mathematical assumptions or results were changed. See [R5 source audit](SOURCE_AUDIT_R5.json). R4 regression functions remain unchanged; the source checker additionally checks the R5 organization.

## R4: distance from an executed prefix

The new [distance section](crash_distance.tex) defines a state-dependent minimum future paired turnover under the remaining constraints, with the initial-state critical turnover as a special case. It proves dynamic consistency, gives a signed residual path requirement and a budget-dependent upper terminal loss envelope, and derives necessary resource and holdings tests. A feasible reaching continuation supplies an upper distance bound. These results concern the activity-only law and formal admissibility; they do not solve the global distance numerically or predict a crash. All 65 R3 mathematical statement blocks and 56 proof blocks remain verbatim.

## R3 consolidated preprint

The main text is organized around structural exclusion, resource bounds, path-area geometry and the critical-turnover variational law. Auxiliary resource and two-asset classification results, full large-loss construction proofs, interval verification and historical illustrations are preserved in appendices. The economic interpretation uses the execution-cost identity, explains the controlled-cohort activity clock and geometric price index, and does not treat mathematical feasibility as a self-generated market equilibrium. Unequal calendar-time coefficients furnish a bounded, finite-duration example in which the critical-turnover exponent changes. The remaining positive-capacity optimization is expressly not solved in closed form. The author does not intend journal submission. See the [point-by-point internal review response](REVIEW_RESPONSE_R3.md) and [validation](VALIDATION.md) for the limits of verification.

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
