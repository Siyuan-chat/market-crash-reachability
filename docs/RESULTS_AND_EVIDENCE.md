# Results and evidence

**Final manuscript R03 · 16 December 2026** · [Paper](../paper/paper.pdf) · [Notation guide](../paper/guide.pdf) · [Reproduce](../REPRODUCE.md) · [Related work](RELATED_WORK.md)

The links below open the relevant proofs in the [main source](../paper/paper.tex) and [supplement](../paper/supplement.tex). A numerical replay evaluates one path. Interval calculations bound quantities for a specified schedule. The [Lean guide](../formal/README.md) states the hypotheses of the formal results.

## Which trades count?

A sale funds a purchase of equal value. Paired turnover counts the transfer once. The group must end with zero net dollar flow in each asset. [Definition 2.1](../paper/paper.tex#L74-L91) permits simultaneous purchases and sales of the same asset in C₀. In C₁ each active asset trades in just one direction at almost every instant. [Definition 2.2](../paper/paper.tex#L114-L120) requires both the mean log loss and the loss at the chosen coverage level to meet the target.

## Can a round trip earn cash?

Starting at the benchmark with no external cash flows, restoring share holdings costs a nonnegative amount on every admissible path. Equal dollar purchases and sales can still change the number of shares held.

- [Proposition 2.3 and Corollary 2.4](../paper/paper.tex#L131-L169) give the pathwise proof. [Appendix A.1](../paper/paper.tex#L695-L717) distinguishes cash, benchmark wealth and marked-to-market loss.
- [Endpoint.lean](../formal/Final/Endpoint.lean) derives cost and wealth implications from the supplied integrated identities.

## Why does reversing the order change the result?

For a closed sequence, reversal negates each signed area exactly. [Theorem 3.3](../paper/paper.tex#L210-L229) connects that area to log loss with a uniform cubic error in paired turnover. In the [nine-transfer example](../paper/paper.tex#L233-L238), reversing the order turns losses in all three assets into gains for sufficiently small transfers. [Corollary C.4](../paper/paper.tex#L945-L971) proves the sign reversal.

- [Area.lean](../formal/Final/Area.lean) checks discrete trapezoid areas, reversal, scaling and finite trade sequences. The paper supplies the analytic error estimate.
- The [sequential example](../video/model.py#L23-L60) evaluates the exact scalar flow numerically. [Overlapping orders](../video/flow_curves.py) use different C₀ controls. Both examples preserve the amount and direction of each transfer when reversing order.

## Which graphs admit losses at small turnover?

In a finite bidirectional graph, full-coverage area capacity is positive exactly when every component has at least three vertices. For partial coverage $k=\lceil\alpha N\rceil$, let $n$ count vertices in components of size at least three and let $m$ count two-vertex components. Capacity is positive exactly when $n>0$ and $k\leq n+m$.

- [Theorem 3.4](../paper/paper.tex#L260-L291) gives the graph construction. [Theorem 5.3 and Corollary 5.4](../paper/paper.tex#L434-L480) give the capacity and its positivity criterion. [Area.lean](../formal/Final/Area.lean) covers finite unit trades.
- [Theorem 5.5](../paper/paper.tex#L482-L507) gives the coefficient of the square-root law for small target losses under the homogeneous activity-driven model with positive capacity. At two assets and half coverage, [Corollary 5.6](../paper/paper.tex#L509-L529) gives exponents of one third for $0\leq p<1$ and one quarter for $p=1$.
- [Theorem 6.1](../paper/paper.tex#L531-L569) preserves a quadratic upper bound on losses under a common calendar recovery rate. [Proposition 6.3](../paper/paper.tex#L571-L591) allows first-order losses in a two-asset model with unequal rates. The [geometry and clock checks](../paper/verify_manuscript.py#L233-L395) test specific examples.

## How far can all ten prices fall?

In the normalized power model with $p<2$, [Theorem B.4](../paper/paper.tex#L762-L772) gives $\sum_i x_i^{2-p}\geq1$. With $p=0$, ten prices at or below $0.3$ would make this sum at most $0.9$. [Aggregate.lean](../formal/Final/Aggregate.lean) assumes positive continuous prices and the integrated balance for this argument.

| Result | Analytical proof | Checks and illustrations |
|---|---|---|
| Exact halving | [Construction I](../paper/paper.tex#L1266-L1285) uses C₀ with $K=4\times10^{-18}$ and paired turnover $2\times10^{19}$. | [Rational inequalities](../paper/verify_global_constructions.py) check the constants. The [floating-point replay](../video/global_paths.py#L129-L133) uses $K=1/75$ and turnover 6,000. |
| Arbitrarily severe losses at 90% coverage | [Construction II](../paper/paper.tex#L1287-L1343) keeps all ten prices positive with fixed resource bounds as nine approach zero. [Theorem 4.1](../paper/paper.tex#L359-L381) establishes that suitable fixed positive limits exist for C₁ exactly when $0\leq p<1$. | [Constant checks](../paper/verify_global_constructions.py) cover the explicit C₀ construction. [Numerical trials](../video/global_paths.py#L134-L140) illustrate selected endpoints. |

[Appendix F.4](../paper/paper.tex#L1452-L1526) gives the cut times, smoothing and inventory bounds. [Appendix F.5](../paper/paper.tex#L1528-L1639) extends the uniform bounds to sublinear responses. [Supplement §S4](../paper/supplement.tex#L499-L509) bounds the largest possible common decline between 50% and about 68.38% at the parameters of Construction I.

## Which assets can close at the lower limit twice?

In a complete ten-asset market with $p=0$, $K=2$, two sessions of length 20 and hypothetical rolling ±25% bands, [Corollary 4.4](../paper/paper.tex#L398-L415) places the maximum between five and nine. The result assumes C₁ with finite turnover, inventories and gross share rates, without an additional fixed resource cap.

- **Analytical proof.** [Construction III](../paper/paper.tex#L1392-L1448) pairs assets to give five lower closes in both sessions. [Corollary B.7](../paper/paper.tex#L782-L796) rules out all ten. [Aggregate.lean](../formal/Final/Aggregate.lean) checks the exclusion given the potential comparison.
- **Interval calculation.** [Theorem S2.1](../paper/supplement.tex#L371-L421) uses a different schedule to reach the same five lower limits with turnover below 11.261627 and gross share rate below 0.133. The geometric index falls by more than 16%. The [rational interval program](../paper/verify_rolling.py) and [mpmath program](../paper/certify_five_targets.py) implement separate calculations.
- **Numerical replay.** [Sampled paths](../video/global_paths.py#L164-L231) illustrate the schedule. [Supplement §S4](../paper/supplement.tex#L511-L521) asks for the sharp maximum and the infimum rate for five targets.

## How much more trading is needed?

[Definition 7.1 and Proposition 7.2](../paper/paper.tex#L593-L619) use an infimum over feasible continuations. An empty set gives infinite distance. A budget equal to a finite infimum suffices only if a continuation attains it.

- [Theorem 7.3](../paper/paper.tex#L635-L658) and [Appendix E](../paper/paper.tex#L1135-L1242) give lower bounds. A feasible remaining path gives an upper bound.
- In [§S1.5, equation (S1.17) and Table S1](../paper/supplement.tex#L338-L369), closing the ledgers after transfer eight requires at least two cents. The final transfer costs exactly two cents and achieves the loss target. [Prefix calculations](../video/model.py#L82-L130) and [remaining-budget checks](../paper/verify_manuscript.py#L396-L563) evaluate the example.
- [Distance.lean](../formal/Final/Distance.lean) treats the infimum and Bellman consistency under splitting and joining hypotheses. [Endpoint.lean](../formal/Final/Endpoint.lean) treats the residual test and budget exclusion under its envelope assumptions.

[Research status](STATUS.md) · [Axiom audit](../formal/axioms.txt) · [Report a correction](../CONTRIBUTING.md)
