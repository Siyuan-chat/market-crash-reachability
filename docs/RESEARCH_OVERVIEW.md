# Research overview

[V22-R7 Final (PDF)](https://github.com/Siyuan-chat/market-crash-reachability/blob/main/submission/v22-triple-crash-criteria/V22_R7_Final.pdf) · [Project homepage](https://siyuan-chat.github.io/market-crash-reachability/) · [Source](../submission/v22-triple-crash-criteria/main.tex) · [Evidence](RESULTS_AND_EVIDENCE.md) · [Versions](VERSIONS.md)

## The research question

Can every price finish lower when fundamentals stay fixed and purchases equal sales in dollars for each asset? **Yes, under the model's trading rules.** Consider three assets connected in a triangle. One sequence of nine sufficiently small transfers lowers all three prices. Execute the same transfers in reverse order and all three prices rise. Both sequences leave the same zero dollar balances.

The [film](../video/README.md) shows the two orders side by side. [Section 3](../submission/v22-triple-crash-criteria/main.tex#L131-L234) explains the sign reversal.

## Why order matters

Each transfer sells one asset and buys another for the same dollar amount. For asset $i$, the signed ledger $X_i$ records purchases minus sales, and gross activity $A_i$ records purchases plus sales. The benchmark $F$ stays fixed. The baseline price law in [Section 2](../submission/v22-triple-crash-criteria/main.tex#L35-L130) is

$$
\mathrm{d}S_i=\frac{g(S_i)}{S_i}\,\mathrm{d}X_i-\kappa(S_i-F)\,\mathrm{d}A_i.
$$

The first term moves the price with signed flow. The second pulls it toward the benchmark as trading accumulates. When trading stops, both terms vanish. A purchase early in the sequence leaves more trading activity over which recovery can act.

For a closed ledger, the leading contribution to terminal log loss at small turnover is proportional to the signed area $\int_0^T X_i\,\mathrm{d}A_i$. Reversing the order flips the sign of this area. The terminal balance $X_i(T)$ alone misses that effect.

Buying and selling equal dollar amounts at different prices can change the number of shares held. The model still rules out a profitable round trip that restores share holdings from the benchmark state.

## The paper's definition of systemic drawdown

Let $L_i(T)=\log(F/S_i(T))$. Write $\bar L(T)$ for the mean of those log losses and $Q_\alpha(T)$ for the $k$th largest, where $k=\lceil\alpha N\rceil$. The paper measures the severity of a terminal crisis by

$$
\mathcal C_\alpha(T)=\min\{\bar L(T),Q_\alpha(T)\}.
$$

With ten assets and 90% coverage, a threshold requires both the average loss and the ninth-largest loss to reach it. A temporary fall that reverses before the terminal date does not suffice.

## How far can the mechanism go?

- **Large losses and price limits.** [Section 4](../submission/v22-triple-crash-criteria/main.tex#L235-L346) gives both barriers and feasible trades. In the two-session construction, one asset in each disjoint pair closes at 75% of its starting price, then at 56.25%. This requires the stated parameters, trading graph and resources.
- **Minimum turnover.** [Section 5](../submission/v22-triple-crash-criteria/main.tex#L347-L468) studies how much paired trading a small target requires. With positive path-area capacity and no binding session rules, the leading turnover cost scales with the square root of the target. At full coverage, second-order capacity is positive exactly when every connected component has at least three assets.
- **Recovery over time.** [Section 6](../submission/v22-triple-crash-criteria/main.tex#L469-L524) adds recovery during elapsed time. Small losses in every asset remain possible under a common finite recovery rate when every asset belongs to a triangle. Unequal rates can change the leading order.
- **After trading begins.** [Section 7](../submission/v22-triple-crash-criteria/main.tex#L525-L632) asks how much more turnover could bring the current state to crisis while closing all dollar ledgers. Its bounds can rule out a target under a specified remaining budget.

## Research FAQ

### Why does a rate cap matter?

Under activity-driven recovery, speeding up the same ordered path preserves terminal prices. A fixed cap on the gross share rate can prevent the trades from fitting into the available time.

### Which results are formally proved or interval certified?

The final paper gives analytical arguments. The [evidence guide](RESULTS_AND_EVIDENCE.md) lists the scope of the numerical checks, earlier interval certificates and [Lean proofs](../formal/README.md). The [status page](STATUS.md) dates the review records by edition.

### What does mathematical reachability mean?

It means that at least one path satisfies the stated rules and achieves the target. This gives no estimated probability, trading profit or explanation of an observed crash.

### How do I reproduce and cite the results?

Use the [commands for the relevant edition](../REPRODUCE.md) and the [citation guide](VERSIONS.md). For the earlier physical-time framework see the [V14-R1 PDF](../submission/v14-turnover-dissipation/manuscript.pdf) and the [original supplement](../supplementary/supplementary.pdf).

## Earlier editions and translations

The V20 review [PDF](../submission/v20-gate4-siam-review/V20_EN_SIAM_Review.pdf) and [source](../submission/v20-gate4-siam-review/main.tex) use earlier section numbers. The [physical-time editions](VERSIONS.md) use a different recovery law.

[中文审阅文本（2026 年 11 月）](../research/v20-gate3/gate4/review_source_2026-11-12/Chinese_Full_Review_Source_SIAM_Aligned_v20.md) · [早期中文译本](../translations/zh-CN/README.md) · [旧版の日本語訳](../translations/ja/README.md)

The December English edition incorporates later revisions. Check the edition date when matching passages across languages.

For the earlier elasticity barriers and pulse schedules, see the [archived V14-R1 overview](https://github.com/Siyuan-chat/market-crash-reachability/blob/cc9a5507e742c9db440441288249b9ad57ea85ca/docs/RESEARCH_OVERVIEW.md).
