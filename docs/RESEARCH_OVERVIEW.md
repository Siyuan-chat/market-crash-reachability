# Research overview

[English paper](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) · [Source](../submission/v20-gate4-siam-review/main.tex) · [Evidence](RESULTS_AND_EVIDENCE.md) · [Versions](VERSIONS.md)

## The research question

If each asset finishes with equal dollar purchases and sales, can all prices finish lower? In this model they can. For three assets, a sequence of nine transfers can lower all three prices slightly while closing every dollar ledger. The order of the transfers matters.

A simple distinction explains why the question is meaningful. Buying and later selling the same dollar amount at different prices transfers different numbers of shares. Closing the dollar ledger alone leaves share holdings free to change. Proposition 2.4 examines what happens when both dollars and holdings return to their initial values.

## What drives prices in V20?

The benchmark $F$ stays fixed. For asset $i$, $X_i$ records purchases minus sales in dollars, and $A_i$ records purchases plus sales. The transaction price $S_i$ evolves according to equation (2.1),

$$
\mathrm{d}S_i=\frac{g(S_i)}{S_i}\,\mathrm{d}X_i-\kappa(S_i-F)\,\mathrm{d}A_i.
$$

The first term is price impact. The second draws the price toward its benchmark as trading accumulates. With zero trading both increments vanish. Waiting by itself has no effect. Earlier [physical-time editions](VERSIONS.md) use a different recovery law, so their rate bounds and certificates need their own hypotheses.

## The paper's definition of systemic drawdown

Let $L_i(T)=\log(F/S_i(T))$. Write $\bar L(T)$ for the mean of those log losses and $Q_\alpha(T)$ for the $k$th largest, where $k=\lceil\alpha N\rceil$. Definition 2.3 measures a crisis by

$$
\mathcal C_\alpha(T)=\min\{\bar L(T),Q_\alpha(T)\}.
$$

With ten assets and 90% coverage, a threshold requires both the average loss and the ninth-largest loss to reach it. A temporary fall that reverses before the terminal date does not suffice.

## Results and qualifications

- **Two assets.** A small trade may fail to produce a positive mean log loss even when a larger reversal succeeds. Section 4 treats the role of the response exponent and the size of the reversal.
- **Ten assets.** Section 8 constructs a path ending with every price at half its benchmark. A second family makes nine prices arbitrarily small for each fixed exponent in $[0,1)$. The analytical parameter choices differ from the examples plotted in Figures 3 and 4.
- **Rolling limits.** The same five assets in a ten-asset example can close at the lower limit twice. Each ends at $0.75^2=0.5625$ of its initial price. Under the specified constraints the largest possible number is still between five and nine.

## Research FAQ

### Why does a rate cap matter?

With no rate cap the model permits a change of execution speed that preserves terminal prices. Compressing the path can violate a fixed cap. Sections 5–7 bound the inventory, turnover and execution time available to a path.

### Which results are formally proved or interval certified?

The [evidence guide](RESULTS_AND_EVIDENCE.md) separates the V20 proofs and internal interval checks from the [Lean formalization](../formal/README.md) of earlier results. The [open questions](STATUS.md) remain unresolved even when a software check passes.

### What does mathematical reachability mean?

It means that at least one path satisfies the stated rules and achieves the target. This gives no estimated probability, trading profit or explanation of an observed crash.

### How do I reproduce and cite the results?

Use the [commands for the relevant edition](../REPRODUCE.md) and the [citation guide](VERSIONS.md). For the earlier physical-time framework see the [V14-R1 PDF](../submission/v14-turnover-dissipation/manuscript.pdf) and the [original supplement](../supplementary/supplementary.pdf).

## Other languages

[中文审阅文本（2026 年 11 月）](../research/v20-gate3/gate4/review_source_2026-11-12/Chinese_Full_Review_Source_SIAM_Aligned_v20.md) · [早期中文译本](../translations/zh-CN/README.md) · [旧版の日本語訳](../translations/ja/README.md)

The December English edition incorporates later revisions. Check the edition date when matching passages across languages.

For the earlier elasticity barriers and pulse schedules, see the [archived V14-R1 overview](https://github.com/Siyuan-chat/market-crash-reachability/blob/cc9a5507e742c9db440441288249b9ad57ea85ca/docs/RESEARCH_OVERVIEW.md).
