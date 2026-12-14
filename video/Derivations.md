# How the bounds and constructions fit together

The [manuscript](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex) is the sole scientific source. Times below refer to the narrated film. All losses are changes in model prices or indices. A dollar ledger tracks purchases minus sales. It does not measure the value of a portfolio.

## 00:05–00:28 · What a closed ledger leaves behind

Use the [normalized power law](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L452-L469) with $F=\eta=1$. At $p=K=1$, write $P$ for one price and $X,A$ for its signed and gross dollars. Then

$$
d(P-1)=dX-(P-1)dA,\qquad
1-P(T)=\int_0^T (P-1)\,dA\quad\text{if }X(T)=0.
$$

Total variation is small when turnover $M$ is small. The price gap is $O(M)$, so integrating the recovery term against $dA$ costs another factor $M$. Hence $P-1=X+O(M^2)$ along the path. Substitute this expression in the terminal integral. At closure the gap is $O(M^2)$, so taking the negative logarithm adds only $O(M^4)$. Thus

$$
L=-\log P(T)=\int X\,dA+O(M^3).
$$

This explains why the shaded quantity is the **net dollar balance** integrated against activity. The blue curve below it is the price obtained by solving the price equation. The [general local expansion](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L546-L574) introduces the coefficient $\kappa/D_F$.

**Execution choices.** The opening uses two sequential 20¢ transfers. Within either order, fraction $(1-\cos(\pi t))/2$ executes by normalized time $t$. The exact price flow is evaluated in dollar amount. With $r=e^{-0.20}$, the purchase adds $1-r$ and the sale leaves only $r(1-r)$ of that initial effect. The result is $P=1-(1-r)^2$, a decline near 3.3%.

For the two curved comparisons, [flow_curves.py](flow_curves.py) uses the [nine edge directions](model.py) and a new timing choice in the paper's [simultaneous class](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L435-L450). Orders overlap. Each rate is a Gaussian pulse with standard deviation 0.5, centered at $j+1/2$ for $j=0,\ldots,8$, restricted to $[0,9]$ and normalized to its actual order amount. Reversing the order centers gives $X_{\rm rev}(t)=-X(9-t)$ and reverses the signed area. Changing this timing changes the model output. These floating-point illustrations are additional evaluations of the frozen law. No price curve is drawn by smoothing sampled endpoints.

| Schedule for B | Order size | Forward | Reverse |
| --- | --- | --- | --- |
| Overlapping, simple price change | 20¢ | −1.69% | +1.69% |
| Overlapping, leading log loss | 2¢ | +2.54 bp | −2.54 bp |
| Overlapping, computed log loss | 2¢ | +2.40 bp | −2.40 bp |
| Original sequential, computed log loss | 2¢ | +3.8 bp | −3.8 bp |

The sequential path is preserved in [model.py](model.py) for the final distance calculation. See [the sequential checks](model_notes.md) for the original path.

## 00:28–00:50 · A bound that comes from the ledger

Normalize paired turnover to one and let $2b_i$ be the total activity at node $i$. In its own activity clock $v$, the ledger starts and finishes at zero, and its slope has absolute value at most one. The two dashed lines show the extremal slopes. They bound the actual curved ledger.

$$
|X_i(v)|\le\min(v,2b_i-v),\qquad
\int X_i\,dv\le b_i^2,\qquad \sum_i b_i=1.
$$

At least one $b_i\le1/N$. Maximizing the smallest area therefore gives [the full-coverage bound](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1719-L1731) $\Gamma_1\le1/N^2$. Scaling all transfers by $M$ scales both ledger axes by $M$. With positive capacity and no binding session rules, the [optimal small-target law](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L793-L817) is $M_{\rm crit}=\sqrt{\delta/(K\Gamma_\alpha)}+O(\delta)$ in these units. For a pair the two ledgers are opposite on one activity clock. Their areas cancel in the mean. At half coverage the small-target powers are $1/3$ for $0\le p<1$ and $1/4$ for $p=1$.

## 00:50–01:25 · How far can all N prices fall?

Normalize each price as $x_i=S_i/F$. Put $\nu=2-p>0$ and $Q=\sum_i x_i^\nu$. Multiplication by $\nu x_i^{1-p}$ removes the price factor in the trading term. Every transfer buys and sells equal dollars, so $\sum_i du_i=0$. Consequently

$$
dQ=\nu K\sum_i x_i^{1-p}(1-x_i)\,da_i.
$$

Whenever $Q\le1$, every positive $x_i$ is at most one. Every summand is then nonnegative. From $Q(0)=N$, a continuous completed path cannot cross below one. The quarter disk depicts this sign argument for two coordinates at $p=0$. Its arrows are recovery directions. It is not a simulated price path.

If every terminal log loss is at least $\delta$, every $x_i(T)\le e^{-\delta}$. Combining this with the [aggregate barrier](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1123-L1133) gives

$$
1\le Q(T)\le Ne^{-(2-p)\delta}
\quad\Longrightarrow\quad
\delta\le\frac{\log N}{2-p}.
$$

This bounds the loss shared by **every** asset. It does not impose the same floor on each individual price. At $N=10,p=0$, at least one price remains at or above $1/\sqrt{10}$. The gap between existence and impossibility is [open](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L2504-L2528).

## 01:25–02:04 · Reverse engineering a loss path

At $p=0$, write $x_i=R\sqrt{Y_i}$ with $\sum_iY_i=1$. Then $R^2=Q$. Give every asset the same gross activity rate $a_0$ and put $\rho=Ka_0$. From the previous identity,

$$
\dot R=\rho\left(\sum_i\sqrt{Y_i}-R\right).
$$

A uniform direction makes the sum $\sqrt{10}$. A concentrated direction lowers it, allowing the radius to shrink. Rotating the high component preserves that sum. To recover actual paired flows, prescribe net rates $u_i=x_i[\dot x_i+\rho(x_i-1)]$. They sum to zero. When $|u_i|\le a_0$, purchases and sales $(a_0\pm u_i)/2$ can be matched on the complete graph by the [pairing lemma](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1932-L1946).

With $\psi(x)=x(x-1)$, integrating gives

$$
X_i(T)=\frac{x_i(T)^2-1}{2}+\rho\int_0^T\psi(x_i(t))\,dt.
$$

**All ten.** When one component is high and the others are low, the incremental recovery weight is $W=\psi(x_{\rm high})-\psi(x_{\rm low})$. Cut time into ten intervals of equal integral of $W$. Each asset takes one high interval. This equalizes integrated recovery. The proof smooths the switches, adjusts the cuts by contraction and tunes the low component by continuity to reach $R(T)=\sqrt{10}/2$. Returning to uniform direction makes each price one half. All ten ledgers are equal and sum to zero, hence all close. The [exact existence proof](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1951-L1967) uses $K=4\cdot10^{-18}$ and $M=2\cdot10^{19}$. The separate Blender replay uses $K=1/75,M=6000$. The equal-weight plot in [bounds.py](bounds.py) shows the auxiliary partition before smoothing. Its switching times differ from the numerical trial's.

**Nine targets.** Use nine high intervals. Tune the tenth component until its dollar balance vanishes. The other nine equal balances then vanish together. At the end take $Y_i=q^2$ for each target and $Y_{10}=1-9q^2$. Since $1\le R\le\sqrt{10}$, $0<qR\le q\sqrt{10}\to0$. Both mean log loss and the ninth-largest log loss diverge. The [analytical family](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1972-L1995) keeps prices positive. The displayed replay uses $q=0.01$ and the separate trial parameters in [global_paths.py](global_paths.py).

## 02:04–02:53 · Constructing two lower closes

**Analytical construction.** For $p=0,K=2$, match one target with one compensator. A pure trade in signed direction $\pm1$ solves $dx/dz=\pm1/x-2(x-1)$. The required purchases and sales per unit price change are

$$
B'(s)=\frac{s}{1-2s(s-1)},\qquad D'(s)=\frac{s}{1+2s(s-1)}.
$$

Buy the target from 1 to $h=1.10$ for $B_0$. On $[h,h+\epsilon]$ with $0<\epsilon\le0.01$, $B'>D'$. The purchase and return sale bring the **price** back to $h$ but increase the **dollar balance** by $J(\epsilon)=\int_h^{h+\epsilon}(B'-D')\,ds>0$. The shaded strip in the film is this difference. Let $D_1$ and $D_2$ denote the sales down to $3/4$ and then $9/16$.

$$
L=\left\lceil\frac{D_1+D_2-B_0}{J(0.01)}\right\rceil,\qquad
B_0+LJ(\epsilon)=D_1+D_2.
$$

Continuity and strict increase of $J$ give the required amplitude. Both ledgers close because one is the negative of the other. The [proof](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L2089-L2133) keeps the compensator's cycle endpoints between $5/6$ and 1, the first close between $1.10$ and $1.25$, and the second purchase below its own new upper band. [paired_cycles.py](paired_cycles.py) solves the equation numerically for animation. The 88 cycles have amplitude about 0.00999. Each adds about 0.54¢ to the ledger. The first sale leaves about 22.2¢, which the second sale removes. The stage axis expands the short selling legs so their endpoints remain visible. The underlying data retain the two constant session rates.

**Breadth.** In a complete market, match $m=\lfloor N/2\rfloor$ pairs and run them simultaneously. This achieves $m$ double lower closes for turnover below $4m$. Conversely, if all first closes were at $1-\ell$, the second ceiling would be $1-\ell^2<1$. Recovery would make the aggregate nondecreasing, which contradicts a second universal lower close. The [breadth bracket](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L716-L733) for these parameters is $\lfloor N/2\rfloor\le k^*\le N-1$. At ten assets, whether any of six through nine are possible remains open.

**Separate interval witness.** The [verified schedule](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L2332-L2378) uses nine excursions for each of five pairs. A root bracket closes the paired ledgers, then the compensators transfer 4¢ each around a cycle. The targets close at $9/16$ and each compensator finishes below 1.23. Hence $G^2<(9/16)1.23<0.84^2$, a geometric index decline over 16%. This certificate belongs only to the nine-excursion construction. In the 88-cycle replay the geometric index is about 0.8434. The two figures have distinct parameters and schedules.

## 02:53–03:08 · Proving an exact remaining distance

A crisis requires the mean log loss and the log loss at the chosen coverage rank to meet the target. The [remaining distance](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L914-L1020) is the infimum of additional turnover over admissible paths that reach this set with every ledger closed. A feasible completion bounds it from above. If the maximum possible loss for a budget is insufficient, that budget supplies a lower bound.

Return to the original sequential three-asset schedule with 2¢ orders. After eight transfers, balances are $0,+2,-2$ cents. Each paired dollar closes at most two dollars of absolute imbalance. Thus $\frac12\sum_i |X_i|=2$ cents are necessary. Selling B to buy C for exactly 2¢ closes the ledgers and exceeds the threshold of two log basis points for every asset. This proves that the remaining distance was exactly 2¢.
