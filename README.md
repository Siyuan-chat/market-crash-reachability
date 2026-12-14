# When Can Markets Crash Without News?

**Siyuan Ye · Independent Researcher · 14 December 2026**

*Final English preprint — V22-R7 Final*

**[Read the paper (PDF; published on successful build)](https://github.com/Siyuan-chat/market-crash-reachability/blob/main/submission/v22-triple-crash-criteria/V22_R7_Final.pdf)** · [PDF build and verification](https://github.com/Siyuan-chat/market-crash-reachability/actions/runs/49291458983) · **[Complete LaTeX source](submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex)**

[Modular source](submission/v22-triple-crash-criteria/main.tex) · [Reproduction guide](REPRODUCE.md) · [Previous versions](docs/VERSIONS.md)

## Research question

Can a market experience broad price losses even when fundamental values are unchanged and every asset's executed-dollar purchases and sales balance?

This work studies deterministic reachability under an effective price-impact and resilience law. Each paired trade reallocates dollars between two assets. Signed dollar flow moves prices; gross trading activity drives recovery toward a fixed benchmark. Although the dollar ledger closes, the price path can remain displaced because the recovery experienced by each asset depends on the sequence of trades.

In the response-adapted price coordinate, this mechanism is expressed by the signed trading-path area:

$$
\mathcal P_i=\int_0^T X_i\,dA_i,\qquad
L_i(T)=\frac{\kappa}{D_F}\mathcal P_i+O(M^3).
$$

Here $X_i$ is the signed dollar ledger, $A_i$ is gross dollar activity, $L_i$ is terminal log loss, and $M$ is total paired turnover.

## Scientific contribution

- **Dissipative market dynamics.** Nonnegative share-round-trip execution costs from the benchmark state coexist with reachable systemic price losses under closed dollar ledgers.
- **Geometry of market stress.** A graph-only path-area capacity characterizes positive second-order reachability and gives the sharp critical-turnover coefficient. Degenerate homogeneous two-asset cases exhibit cubic and quartic loss orders.
- **Global reachability and limits.** Analytical constructions establish severe full or partial coverage under specified resources, together with structural barriers, uniform-resource thresholds and successive lower closes under rolling price bands.
- **Robustness and distance to crisis.** Calendar-time recovery tests the mechanism's dependence on symmetry. A state-dependent minimum remaining-turnover distance and budget-exclusion certificates quantify proximity to a specified terminal crisis set.

The central small-target resource law, for positive graph capacity, is

$$
M_{\mathrm{crit}}(\alpha,\delta)
=\sqrt{\frac{D_F}{\kappa\Gamma_\alpha(G)}}\,\sqrt{\delta}+O(\delta).
$$

The theory concerns conditional stress reachability in the stated model and execution constraints. Empirical calibration and endogenous trading incentives are separate research questions.

## Reproduce

The final scientific text is fixed at [9d23b3b](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1). For a complete, reproducible checkout including the final integrity manifest, use the merged source commit:

~~~sh
git clone https://github.com/Siyuan-chat/market-crash-reachability.git
cd market-crash-reachability
git checkout a9b27af71915f45b50e228c7e10b52062f1444c1
sha256sum -c release/SHA256SUMS_V22_R7_FINAL
python scripts/check_v21_analytic.py
python submission/v22-triple-crash-criteria/check_v22.py
~~~

Use Python 3.11 with assertions enabled. To compile the paper, install pdfLaTeX, BibTeX, the TeX Live mathematical and PGFPlots packages, and unzip the pinned SIAM distribution as described in the [build instructions](submission/v22-triple-crash-criteria/README.md). The [final validation record](submission/v22-triple-crash-criteria/VALIDATION.md), [source audit](submission/v22-triple-crash-criteria/SOURCE_AUDIT_R7_FINAL.json) and [CI build](https://github.com/Siyuan-chat/market-crash-reachability/actions/runs/49291458983) provide the evidence trail. Selected historical results have [Lean proofs](formal/README.md); the final manuscript as a whole is not Lean-formalized.

## Historical editions

The [version archive](docs/VERSIONS.md) identifies earlier manuscripts by immutable commits and archived publication identities. The [English manuscript index](submission/README.md) lists earlier files and editions. Historical source, validation records and translations are retained for provenance, separately from the final paper.

## Citation and rights

Siyuan Ye (2026). *When Can Markets Crash Without News?* Final English preprint. [Frozen source](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1).

Research software is distributed under the [MIT license](LICENSE). The manuscript, figures, data and third-party materials have the separate rights described in [NOTICE.md](NOTICE.md). [Repository map](docs/REPOSITORY_STRUCTURE.md) · [Report a correction](CONTRIBUTING.md).
