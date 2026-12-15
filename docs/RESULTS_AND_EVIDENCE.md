# Results and evidence

[Read the frozen preprint](../paper/paper.pdf) · [Reproduce](../REPRODUCE.md) · [Lean coverage and assumptions](../formal/README.md) · [Related work](RELATED_WORK.md)

All line references identify the [frozen TeX](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.tex). The proofs describe what a trading group can achieve under specified rules. A numerical replay evaluates a particular path. Interval calculations bound quantities for the stated example. Each Lean result depends on the hypotheses of its module.

## Which trades count?

A sale funds a purchase of equal value. Each asset must finish with zero net dollar flow. Paired turnover counts the transfer once. In [class C₀](../paper/paper.tex#L426-L441), an asset can be bought and sold simultaneously. In C₁, each active asset trades in just one direction at almost every instant. The [target](../paper/paper.tex#L464-L470) requires both mean log loss and the loss at the chosen coverage level to meet the threshold.

## Can a round trip earn cash?

Starting at the benchmark with no external cash flows, restoring share holdings costs a nonnegative amount on every admissible path. Equal dollar purchases and sales can still change the number of shares held.

- [§2 · Conservation and dissipation](../paper/paper.tex#L472-L518) gives the pathwise proof. [Appendix A](../paper/paper.tex#L1050-L1066) distinguishes cash, benchmark wealth and marked-to-market loss.
- [Endpoint.lean](../formal/Final/Endpoint.lean) derives cost and wealth implications from the supplied integrated identities.

## Why does reversing the order change the result?

For a closed sequence, reversal negates each signed area exactly. The [§3 expansion](../paper/paper.tex#L547-L573) connects that area to log loss with a uniform cubic error in paired turnover. The [triangle and reversal proofs](../paper/paper.tex#L1550-L1582) give opposite price signs for sufficiently small transfers.

- [Area.lean](../formal/Final/Area.lean) checks discrete trapezoid areas, reversal, scaling and finite trade sequences. The paper supplies the analytic error estimate.
- [Sequential example](../video/model.py#L23-L60) evaluates the exact scalar flow numerically. [Overlapping orders](../video/flow_curves.py) use different C₀ controls. Both examples preserve the amount and direction of each transfer when reversing order.

## Which graphs admit losses at small turnover?

For a finite bidirectional graph, every component must have at least three vertices for positive full-coverage area capacity. This condition is sufficient too. At partial coverage $k=\lceil\alpha N\rceil$, let $n$ count vertices in components of size at least three and let $m$ count two-vertex components. Positivity requires and suffices that $n>0$ and $k\leq n+m$.

- [Graph proof](../paper/paper.tex#L594-L622) · [Capacity and optimization](../paper/paper.tex#L751-L791) · [Partial-coverage proof](../paper/paper.tex#L1714-L1717) · [Finite unit-trade results in Lean](../formal/Final/Area.lean).
- [§5 · Critical turnover](../paper/paper.tex#L793-L818) gives the precise coefficient of the square-root law for small target log losses with positive capacity and no binding intermediate price equalities or session rules. At two assets and half coverage, [higher-order terms](../paper/paper.tex#L839-L854) give exponents of one third for $0\leq p<1$ and one quarter for $p=1$.
- [§6 · Calendar recovery](../paper/paper.tex#L858-L911) preserves a quadratic upper bound on losses under a common rate. [Unequal rates](../paper/paper.tex#L896-L911) allow first-order losses in a specific two-asset model. [Geometry and clock regressions](../checks/manuscript.py#L232-L356) test examples. The proofs of the exact coefficients remain in the paper.

## How far can all ten prices fall?

[§4](../paper/paper.tex#L636-L640) separates the common-loss barrier from bounds on individual assets. In the normalized power model with $p<2$, the [aggregate proof](../paper/paper.tex#L1123-L1133) gives $\sum_i x_i^{2-p}\geq1$. With $p=0$, ten prices at or below $0.3$ would make this sum at most $0.9$. [Aggregate.lean](../formal/Final/Aggregate.lean) assumes positive continuous prices and the integrated balance for this argument.

| Result | Analytic construction | Separate checks and illustrations |
|---|---|---|
| Exact halving | [Construction I](../paper/paper.tex#L1949-L1967) uses C₀ with $K=4\times10^{-18}$ and paired turnover $2\times10^{19}$. | [Rational inequalities](../checks/construction.py) check constants. The [floating-point replay](../video/global_paths.py#L129-L133) uses $K=1/75$ and turnover 6,000. |
| Arbitrarily severe losses at 90% coverage | [Construction II](../paper/paper.tex#L1970-L2027) keeps all ten prices positive with fixed resource bounds as nine approach zero. [The exponent classification](../paper/paper.tex#L675-L697) and [uniform resource proof](../paper/paper.tex#L2220-L2330) address the C₁ result for $0\leq p<1$. | [Constant checks](../checks/construction.py) cover the explicit C₀ construction. [Finite numerical trials](../video/global_paths.py#L134-L140) illustrate selected endpoints. |

Both constructions use [cut times, smoothing and inventory bounds](../paper/paper.tex#L2143-L2219). The analytic existence arguments are essential. The [replay notes](../video/global_notes.md) explain what the plotted samples measure.

## Which assets can close at the lower limit twice?

In a complete ten-asset market with $p=0$, $K=2$, two sessions of length 20 and hypothetical rolling ±25% bands, the [breadth bounds](../paper/paper.tex#L717-L734) give five to nine under C₁ with finite turnover, inventories and gross share rates, without an additional fixed resource cap.

- **Analytic proof.** [Construction III](../paper/paper.tex#L2083-L2141) pairs assets to give five lower closes in both sessions. The [exclusion proof](../paper/paper.tex#L1143-L1157) rules out all ten. [Aggregate.lean](../formal/Final/Aggregate.lean) checks the exclusion given the potential comparison.
- **Interval-checked example.** A [different schedule](../paper/paper.tex#L2332-L2378) reaches the same five lower limits with turnover below 11.261627 and gross share rate below 0.133. The geometric index falls by more than 16%. [Rational interval arithmetic](../checks/rolling.py#L147) and the [earlier checker](../video/witness.py) implement separate calculations.
- **Numerical replay.** [Sampled paths](../video/global_paths.py#L164-L231) illustrate the schedule. The [open question](../paper/paper.tex#L2518-L2534) concerns the sharp maximum and the rate needed for five targets.

## How much more trading is needed?

The [§7 definition and dynamic consistency result](../paper/paper.tex#L917-L940) use an infimum over feasible continuations. Empty sets give infinite distance. For a finite infimum, equality with a budget is sufficient only if a continuation attains it.

- [Budget exclusion](../paper/paper.tex#L956-L988) and [proofs and resource bounds](../paper/paper.tex#L1845-L1926) give lower bounds. A feasible remaining path gives an upper bound.
- In the [nine-transfer example](../paper/paper.tex#L991-L1020), closing the ledgers after transfer eight requires at least two cents. The final transfer costs exactly two cents and achieves the loss target. [Prefix calculations](../video/model.py#L82-L130) and [residual-budget regressions](../checks/manuscript.py#L357-L457) evaluate this example.
- [Distance.lean](../formal/Final/Distance.lean) treats the infimum and Bellman consistency under splitting and joining hypotheses. [Endpoint.lean](../formal/Final/Endpoint.lean) treats the residual test and budget exclusion under its envelope assumptions.

[Research status](STATUS.md) · [Axiom audit](../formal/axioms.txt) · [Report a correction](../CONTRIBUTING.md)
