# How the bounds and constructions fit together

The [manuscript](../paper/paper.tex) supplies the model and proofs. Times refer to the narrated film. The model measures which losses trading can produce under specified constraints. A probability forecast would also require a law for how traders choose their paths.

## 00:00–00:05 · The question

Can every price fall when every dollar balance is zero? Each sale of one asset funds an equal-dollar purchase of another. Each asset starts at its fixed benchmark. Its ledger records cumulative dollars spent buying it minus dollars received selling it. The question concerns the prices left after every ledger closes.

## 00:05–00:21 · Trading activity drives recovery

Use the [normalized power law](../paper/paper.tex#L452-L469) with $F=\eta=1$. At $p=K=1$, write $P$ for one price and $X,A$ for its signed and gross dollars. Then

$$
d(P-1)=dX-(P-1)dA,\qquad
1-P(T)=\int_0^T (P-1)\,dA\quad\text{if }X(T)=0.
$$

The second identity follows by integrating the first from $P(0)=1$. Recovery runs on gross trading activity. When trading stops, $dA=dX=0$, so [the price stands still](../paper/paper.tex#L427-L433). Trading above one pulls the price down through the recovery term. Below one, the same term pushes it up.

In the opening, B is bought for 20¢ and then sold for 20¢. Within either leg, fraction $(1-\cos(\pi t))/2$ executes by normalized time $t$. Measure progress instead by dollars $s$ executed since the start of each leg. During the purchase $dP/ds=2-P$ and during the sale $dP/ds=-P$. With $h=0.20$ and $r=e^{-h}$, the two price paths are

$$
P_{\rm buy}(s)=2-e^{-s},\qquad
P_{\rm sell}(s)=(2-r)e^{-s}.
$$

The sale closes B's ledger. Its price ends at $(2-r)r=1-(1-r)^2$, a decline of about 3.3%.

## 00:21–00:41 · Trade order and signed area

Plot signed purchases $X$ against gross activity $A$. The green area above zero counts positively and the gold area below zero counts negatively. To see why the difference matters, let $M$ be total paired turnover, counting each transfer once. For small $M$ the price gap is $O(M)$, so integrating the recovery term against $dA$ costs another factor $M$. Hence $P-1=X+O(M^2)$ along the path. Substitute this expression in the terminal integral. At closure the gap is $O(M^2)$, so taking the negative logarithm adds only $O(M^4)$. Thus

$$
L=-\log P(T)=\int X\,dA+O(M^3).
$$

The [general local expansion](../paper/paper.tex#L546-L574) multiplies the signed area by $\kappa/D_F$, where $\kappa$ is the recovery coefficient and $D_F=F^2/g(F)$ is the dollar scale for price response $g$.

For the two curved comparisons, [flow_curves.py](flow_curves.py) uses the [nine edge directions](model.py) and a timing choice in the paper's [simultaneous class](../paper/paper.tex#L435-L450). Orders overlap. Each rate is a Gaussian pulse with standard deviation 0.5, centered at $j+1/2$ for $j=0,\ldots,8$, restricted to $[0,9]$ and normalized to its order amount. Reversing the order centers keeps each trade's direction, gives $X_{\rm rev}(t)=-X(9-t)$ and reverses the signed area. All three terminal prices fall in the forward example and rise in the reverse. The curves come from numerical integration of the price equation.

**Two schedules for B.** At 2¢ per order, overlapping execution gives a forward log loss of about 2.4 basis points. Executing one order at a time gives about 3.8 basis points. The [sequential calculation](model_notes.md) returns in the distance example at 02:40. A positive log loss means a price decline.

| Schedule for B | Order size | Forward | Reverse |
| --- | --- | --- | --- |
| Overlapping, simple price change | 20¢ | −1.69% | +1.69% |
| Overlapping, leading log loss | 2¢ | +2.54 bp | −2.54 bp |
| Overlapping, computed log loss | 2¢ | +2.40 bp | −2.40 bp |
| Original sequential, computed log loss | 2¢ | +3.8 bp | −3.8 bp |

## 00:41–00:48 · Dollars and shares

Each executed dollar buys or sells $1/P$ shares at the current price. Integrating along B's opening trades gives the quantities bought and sold.

$$
\int_0^h\frac{ds}{2-e^{-s}}
=\frac12\log(2e^h-1)\approx0.183295,
$$

$$
\int_0^h\frac{e^s}{2-e^{-h}}\,ds
=\frac{e^h-1}{2-e^{-h}}\approx0.187428.
$$

The two 20¢ trades leave the position about 0.004133 shares smaller. What if the share position itself returns to its starting value?

In the general model let $S$ start at benchmark $F$, with positive response $g$ and recovery coefficient $\kappa>0$. Define $E(S)=\int_F^S (v-F)/g(v)\,dv$. It is nonnegative on either side of $F$. The [execution cost identity](../paper/paper.tex#L474-L499) follows by integrating $dX-F\,d\theta=(S-F)\,dX/S$. When the change in shares is zero, this gives

$$
X(T)=E(S(T))+\kappa\int_0^T\frac{(S-F)^2}{g(S)}\,dA\ge0.
$$

Both terms are nonnegative and the integral is strictly positive for a nonconstant price path. Summing over assets gives the [round-trip cost bound](../paper/paper.tex#L504-L518). Starting at the benchmark without external cash flows, returning all share positions to their initial values cannot earn a profit.

## 00:48–01:04 · The aggregate floor

Normalize each price as $x_i=S_i/F$. With signed and gross ledgers $u_i=X_i/D_F$ and $a_i=A_i/D_F$, the price equation is $dx_i=x_i^{p-1}du_i-K(x_i-1)da_i$, where $K=\kappa D_F$.

Put $\nu=2-p>0$ and $Q=\sum_i x_i^\nu$. Multiplication by $\nu x_i^{1-p}$ removes the price factor in the trading term. Every transfer buys and sells equal dollars, so $\sum_i du_i=0$. Consequently

$$
dQ=\nu K\sum_i x_i^{1-p}(1-x_i)\,da_i.
$$

Whenever $Q\le1$, every positive $x_i$ is at most one. Every summand is then nonnegative. From $Q(0)=N$, a continuous completed path cannot cross below one. For two coordinates at $p=0$, the region $Q\le1$ is a quarter disk. Arrows in this region show the direction of recovery.

## 01:04–01:19 · A limit on the loss shared by every asset

If every terminal log loss is at least $\delta$, every $x_i(T)\le e^{-\delta}$. Combining this with the [aggregate barrier](../paper/paper.tex#L1123-L1133) gives

$$
1\le Q(T)\le Ne^{-(2-p)\delta}
\quad\Longrightarrow\quad
\delta\le\frac{\log N}{2-p}.
$$

At $N=10,p=0$, suppose all ten prices fall by at least 70%. Each normalized price would be at most 0.3, so $Q\le10\times0.3^2=0.9<1$. This contradicts the floor. At least one price must remain at or above $1/\sqrt{10}$. The exact maximum loss shared by all ten remains [open](../paper/paper.tex#L2504-L2528).

## 01:19–01:44 · Constructing a common loss

At $p=0$, write $x_i=R\sqrt{Y_i}$ with $\sum_iY_i=1$. Then $R^2=Q$. Give every asset the same gross activity rate $a_0$ and put $\rho=Ka_0$. From the previous identity,

$$
\dot R=\rho\left(\sum_i\sqrt{Y_i}-R\right).
$$

A uniform direction makes the sum $\sqrt{10}$. A concentrated direction lowers it, allowing the radius to shrink. Rotating the high component preserves that sum. To recover actual paired flows, prescribe net rates $v_i=x_i[\dot x_i+\rho(x_i-1)]$. They sum to zero. When $|v_i|\le a_0$, purchases and sales $(a_0\pm v_i)/2$ can be matched on the complete graph by the [pairing lemma](../paper/paper.tex#L1932-L1946).

With $\psi(x)=x(x-1)$, integrating gives

$$
X_i(T)=\frac{x_i(T)^2-1}{2}+\rho\int_0^T\psi(x_i(t))\,dt.
$$

**All ten.** When one component is high and the others are low, the incremental recovery weight is $W=\psi(x_{\rm high})-\psi(x_{\rm low})$. Cut time into ten intervals of equal integral of $W$. Each asset takes one high interval. This equalizes integrated recovery. The proof smooths the switches, adjusts the cuts by contraction and tunes the low component by continuity to reach $R(T)=\sqrt{10}/2$. Returning to uniform direction makes each price one half. All ten ledgers are equal and sum to zero, hence all close. The [exact existence proof](../paper/paper.tex#L1951-L1967) uses $K=4\cdot10^{-18}$ and $M=2\cdot10^{19}$. The separate Blender replay uses $K=1/75,M=6000$. The equal-weight plot in [bounds.py](bounds.py) shows the auxiliary partition before smoothing. Its switching times differ from the numerical trial's.

## 01:44–01:53 · Nine targets

A [different family of paths](../paper/paper.tex#L1972-L1995) gives each of nine targets one high interval. Tune the tenth component until its dollar balance vanishes. The other nine equal balances then vanish together. At the end take $Y_i=q^2$ for each target and $Y_{10}=1-9q^2$. Since $1\le R\le\sqrt{10}$, $0<qR\le q\sqrt{10}\to0$ as $q$ decreases to zero. Every price stays positive on each path. The tenth asset carries the remaining weight, so $Q=R^2\ge1$ throughout. Both mean log loss and the ninth-largest log loss diverge.

The proof fixes $K=10^{-17}$ and $M=10^{20}$ across this family. The numerical replay uses $q=0.01$ and the separate trial parameters in [global_paths.py](global_paths.py).

## 01:53–02:09 · Two consecutive lower closes

Each session permits prices from 75% to 125% of the previous close. Starting from one, the two successive lower limits are $3/4$ and $(3/4)^2=9/16$.

**Analytical construction.** For $p=0,K=2$, match one target with one compensator. A pure trade in signed direction $\pm1$ solves $dx/dz=\pm1/x-2(x-1)$. The required purchases and sales per unit price change are

$$
B'(s)=\frac{s}{1-2s(s-1)},\qquad D'(s)=\frac{s}{1+2s(s-1)}.
$$

Buy the target from 1 to $h=1.10$ for $B_0$. On $[h,h+\epsilon]$ with $0<\epsilon\le0.01$, $B'>D'$. The purchase and return sale bring the **price** back to $h$ but increase the **dollar balance** by $J(\epsilon)=\int_h^{h+\epsilon}(B'-D')\,ds>0$. The shaded strip in the film is this difference. Let $D_1$ and $D_2$ denote the sales down to $3/4$ and then $9/16$.

$$
L=\left\lceil\frac{D_1+D_2-B_0}{J(0.01)}\right\rceil,\qquad
B_0+LJ(\epsilon)=D_1+D_2.
$$

Continuity and strict increase of $J$ give the required amplitude. Both ledgers close because one is the negative of the other. The [proof](../paper/paper.tex#L2089-L2133) keeps the compensator's cycle endpoints between $5/6$ and 1, the first close between $1.10$ and $1.25$, and the second purchase below its own new upper band. [paired_cycles.py](paired_cycles.py) solves the equation numerically for animation. The 88 cycles have amplitude about 0.00999. Each adds about 0.54¢ to the ledger. The first sale leaves about 22.2¢, which the second sale removes. The stage axis expands the short selling legs so their endpoints remain visible. The underlying data retain the two constant session rates.

## 02:09–02:23 · How many can reach both limits?

In a complete market, match $m=\lfloor N/2\rfloor$ disjoint pairs and run them simultaneously. This achieves $m$ double lower closes for turnover below $4m$. Conversely, if every first close were at $1-\ell$ with $\ell=1/4$, the second ceiling would be $(1-\ell)(1+\ell)=1-\ell^2<1$. All prices would stay below the benchmark during the second session, so recovery would make $Q$ nondecreasing. A second universal lower close would decrease it. The [breadth bracket](../paper/paper.tex#L716-L733) for these parameters is $\lfloor N/2\rfloor\le k^*\le N-1$. At ten assets, whether any of six through nine are possible remains open.

**Separate interval witness.** The [verified schedule](../paper/paper.tex#L2332-L2378) uses nine excursions for each of five pairs. A root bracket closes the paired ledgers, then the compensators transfer 4¢ each around a cycle. The targets close at $9/16$ and each compensator finishes below 1.23. Hence $G^2<(9/16)1.23<0.84^2$, a geometric index decline over 16%. This certificate belongs only to the nine-excursion construction. In the 88-cycle replay the geometric index is about 0.8434. The two figures have distinct parameters and schedules.

## 02:23–02:40 · How much trading does it take?

Normalize paired turnover to one and let $2b_i$ be the total activity at node $i$. In its own activity clock $v$, the ledger starts and finishes at zero, and its slope has absolute value at most one. Bounding the ledger from either endpoint puts it under a triangle of base $2b_i$ and height $b_i$.

$$
|X_i(v)|\le\min(v,2b_i-v),\qquad
\int X_i\,dv\le b_i^2,\qquad \sum_i b_i=1.
$$

At least one $b_i\le1/N$. Maximizing the smallest area therefore gives [the full-coverage bound](../paper/paper.tex#L1719-L1731) $\Gamma_1\le1/N^2$. Scaling all transfers by $M$ scales both ledger axes by $M$. With positive area capacity $\Gamma_\alpha$ and no binding session rules, the [optimal small-target law](../paper/paper.tex#L793-L817) in normalized units is

$$
M_{\rm crit}=\sqrt{\delta/(K\Gamma_\alpha)}+O(\delta).
$$

Quadrupling a sufficiently small log-loss target therefore roughly doubles the required turnover. For a pair the two ledgers are opposite on one activity clock. Their areas cancel in the mean. At half coverage the [two-asset turnover exponents](../paper/paper.tex#L839-L848) are $1/3$ for $0\le p<1$ and $1/4$ for $p=1$.

## 02:40–02:58 · Distance to crisis

A crisis requires the mean log loss and the log loss at the chosen coverage rank to meet the target. The [remaining distance](../paper/paper.tex#L914-L1020) is the infimum of additional turnover over admissible paths that reach this set with every ledger closed. A feasible completion bounds it from above. If the maximum possible loss for a budget is insufficient, that budget supplies a lower bound.

Return to the original sequential three-asset schedule with 2¢ orders. After eight transfers, balances are $0,+2,-2$ cents. Each paired dollar closes at most two dollars of absolute imbalance. Thus $\frac12\sum_i |X_i|=2$ cents are necessary. Selling B to buy C for exactly 2¢ closes the ledgers. The terminal log losses of A, B and C are about 4.07, 3.77 and 3.47 basis points. Each exceeds the two-basis-point target, proving that the remaining distance was exactly 2¢.

## 02:58–03:08 · Crash reachability

**Can a crash happen without news?** The constructions give examples with fixed fundamentals. The aggregate floor rules out some larger losses.

**How much trading does it take?** The answer depends on the severity, the required coverage and the trading constraints.

**How far is the market from that threshold today?** A calculation for a particular market requires its current state, a specified target and admissible future trades. The two-cent result applies to the worked example.
