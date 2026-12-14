# R6 response to adversarial review

R6 is a theoretical preprint revision, not a journal submission. Baseline: [R5](https://github.com/Siyuan-chat/market-crash-reachability/commit/70edd333d90c857f69bab31d42b4fcece92b282a).

| Review point | R6 treatment |
|---|---|
| Main text too skeletal | Eight sections; sparse topology and capacity compactness statements and proofs, uniform-resource and holdings classification, rolling-limit statements, and hybrid persistence restored. Technical estimates and full pair proof remain in appendices. |
| Nonnegative round-trip cost | New corollary derives dissipative extended benchmark wealth and pathwise nonnegative share-round-trip cost from the benchmark. Strictness requires nonconstant prices. No general no-arbitrage or transaction-triggered manipulation claim. |
| Extreme sufficient resources | Main discussion uses the radial/directional construction and retains the uncalibrated-budget limitation; explicit constants and necessary lower bound remain in the supporting analysis. |
| Higher-order capacity degeneracy | New corollary: cubic loss order for homogeneous two assets with p<1, quartic for p=1, preserving higher-p exclusion scopes. |
| Small-graph capacities | Four analytical brackets, from graph inclusion and scaled covering witnesses; no unperformed global optimization claimed. |
| Current-state distance | Five nonterminal prefix diagnostics and the terminal target state, with an exact ledger-closure distance at the penultimate prefix. Table is rounded numerical evaluation, not interval certification. No HJB extension. |
| Control space | Completed-path 1-Lipschitz total-turnover clock introduced, preserving timing and class constraints. |
| Robustness | Common and heterogeneous calendar results presented together in main text. |
| Internal traces, notation | Remove visible version footnote, old task IDs and obsolete V16 discussion; retain immutable commit references for reproducibility rather than invent an archival DOI. Clarify scoped notation, without broad mechanical symbol substitution in historical proofs. |
| Verification | Preserve prior math blocks after explicit relabel/wording changes, add two corollaries, targeted numerical checks and recursive source audit. Full R6 CI/render and external review remain pending. |

The manuscript's original scope is maintained: fixed fundamentals and mathematical admissibility do not imply universal order-book reachability or real-market legal certification. The exact current-state value and general graph capacities remain open.
