# When Can Markets Crash Without News?

The [final manuscript](../../paper/paper.tex) supplies the results. Dollar amounts use the normalization in the paper. Each sale finances a purchase of the same dollar amount. Paired turnover counts one side of each transfer. The [numerical record](model-checks.json) lists all quantities before display rounding.

## 00:00 • The boundary

Ten assets start at their common benchmark. In the complete network with power exponent $p=0$ and no price bands, all ten can fall by half while their net dollar purchases vanish. A simultaneous drop of at least 70% is impossible. The opening compares endpoints and hypothetical targets. No path reaching the excluded target is plotted.

## 00:16 • The trading clock

The manuscript discusses information revelation and liquidity recovery in the introduction and Appendix A. Its question here concerns the losses accessible under balanced dollar flows.

For $p=K=1$ and $F=\eta=1$, let $X$ denote net dollar purchases, $A$ cumulative gross dollars and $P$ the price. In the activity-driven baseline,

$$dP=dX-(P-1)dA.$$

A pause freezes both terms. Use the first two transfers A → B and B → C from [model.py](../model.py). On B's purchase, measuring progress by gross dollars $s$ gives $dP/ds=2-P$. On its sale, $dP/ds=-P$. With $h=0.20$ the price goes from $1$ to $2-e^{-h}$ and ends at $1-(1-e^{-h})^2$. The final simple decline is about 3.3%. This step closes B's ledger only.

The share amounts bought and sold are $\tfrac12\log(2e^h-1)$ and $(e^h-1)/(2-e^{-h})$. Their difference is negative. Starting at the benchmark and without external cash flows, the manuscript's dissipation identity rules out a profitable round trip restoring all share positions. See the price dynamics and execution-cost identity in §2.

## 00:43 • Order and area

In [flow_curves.py](../flow_curves.py) the nine directed transfers follow normalized Gaussian pulses on $[0,9]$, with width 0.5 and centers $j+\tfrac12$. Reverse their chronology while retaining each arrow's direction. Every ledger closes in both runs. For 20¢ orders the plotted forward and reverse simple returns of B are −1.69% and +1.69%.

Switch to 2¢ orders for the area illustration. The terminal identity $1-P(T)=\int(P-1)dA$ and $P-1=X+O(M^2)$ give the small-turnover expansion

$$L=-\log P(T)=\int X\,dA+O(M^3).$$

The general leading coefficient is $\kappa/D_F$. The positive lobes count toward log loss and the negative lobe subtracts from it. Reversal negates the area exactly. B's signed-area term is 2.54 bp while its numerically integrated log loss is 2.40 bp. During the dilation the map $(A,X)\mapsto(\lambda A,\lambda X)$ uses exact linear scaling of the flow schedule. For $\lambda$ between one half and one, order sizes vary from 1¢ to 2¢. The area increases by a factor of four.

The optimal small-target law in normalized units is $M_{\rm crit}\sim\sqrt{\delta/(K\Gamma_\alpha)}$ with $\Gamma_\alpha>0$ and no binding session constraints or intermediate price equalities. It concerns optimization over paths. The nine-trade illustration does not establish optimality. For half coverage on two assets the paper also derives exponents $1/3$ and $1/4$ in the specified degenerate cases. See §§3 and 5.

## 01:10 • The aggregate bound

Let $x_i=S_i/F$, write $u_i,a_i$ for normalized signed and gross dollars and use the power law $p<2$. Then

$$dx_i=x_i^{p-1}du_i+K(1-x_i)da_i.$$

Multiplying by $(2-p)x_i^{1-p}$ and summing removes the direct terms because each transfer gives $\sum_i du_i=0$. For $Q=\sum_i x_i^{2-p}$ this yields

$$dQ=(2-p)K\sum_i x_i^{1-p}(1-x_i)da_i.$$

At and below $Q=1$, every positive $x_i$ is at most one, so all recovery terms are nonnegative. Continuity and $Q(0)=N$ imply $Q\ge1$. The quarter disk illustrates this level set for two coordinates at $p=0$. Its moving marker follows the geometric boundary. Arrows show the recovery field for equal gross activity rates.

If all log losses reach $\delta$, then $1\le Q(T)\le Ne^{-(2-p)\delta}$, giving $\delta\le\log N/(2-p)$. At $N=10,p=0$, a 70% fall in every asset would give $Q\le0.90$. A halving gives $Q=2.50$ and still needs a construction. The exact supremum remains open.

## 01:42 • Constructing the loss

For $p=0$, write $x_i=R\sqrt{Y_i}$, $\sum_iY_i=1$ and $R=\sqrt Q$. Equal gross activity rates $a_0$ imply

$$\dot R=K a_0\left(\sum_i\sqrt{Y_i}-R\right).$$

Concentration lowers the sum of square roots. Rotating the high weight allows recovery contributions to be equalized. The normalized balance satisfies

$$u_i(T)=\tfrac12(x_i(T)^2-1)+K a_0\int_0^T x_i(t)(x_i(t)-1)\,dt.$$

The proof partitions by integrated excess contribution, smooths the switches, corrects the cut times, and tunes the low weight. The pairing lemma supplies admissible bilateral flows. Theorem F.3 permits simultaneous purchases and sales at the same asset. Sequential executions approach these prices at the same turnover, as [Remark F.9](../../paper/paper.pdf#page=41) explains. At $R(T)=\sqrt{10}/2$ and uniform weights every price is $1/2$. Equal balances summing to zero vanish individually.

**Analytical existence** uses $K=4\times10^{-18},T=40,M=2\times10^{19}$. **Numerical replay** uses the [radial solver](../global_paths.py) at $K=1/75,M=6000$. The wheel follows the radius and relative weights of the same samples as the Blender layers. Its numbered markers label the assets. The interval strip follows the calibrated switch times. Animation time expands fast changes in direction.

The nine-target family has a distinct path. Each target has $Y_i=q^2$ at the end, so $0<x_i=qR\le q\sqrt{10}\to0$ as $q\downarrow0$. The displayed floating-point example uses $q=0.01$. The final price is positive. See §4 and the construction proofs.

## 02:20 • Why p = 1 matters

Keep ten assets on a complete network and require closed dollar ledgers. For 90% coverage, the mean log loss and at least nine individual log losses must reach the target $\delta$. Work in units $F=\eta=1$ with price impact $g_p(s)=s^p$ per share and $p\ge0$.

To push one price from 1 down to $x=e^{-\delta}$, the seller must work against recovery below the benchmark. Even ignoring that resistance, a price drop of magnitude $|ds|$ needs at least $s^{-p}|ds|$ shares. The [gross-sales bound](../../paper/paper.pdf#page=11) is

$$H_i^-\ge \int_{e^{-\delta}}^1 s^{-p}\,ds.$$

The [animated curves](../threshold.py) plot the right side as the target gets deeper. They are lower bounds on shares sold per target asset. The horizontal axis is log loss.

- For $0\le p<1$, the bound tends to $1/(1-p)$. For $p=1/2$, this limit is two shares.
- At $p=1$, the bound is $\log(1/x)=\delta$. Each halving adds $\log 2$ shares. A fixed finite cap eventually fails.
- For $p>1$, the bound is $(e^{(p-1)\delta}-1)/(p-1)$, which grows exponentially in $\delta$.

A finite lower bound alone cannot establish feasibility. The rotation and compensating asset supply the other direction. Theorem 4.1 proves that a single choice of positive recovery strength $K$, horizon and finite turnover, gross-sales and share-rate limits can support arbitrarily deep losses at 90% coverage exactly for $0\le p<1$. These choices can depend on $p$ and remain fixed as depth increases. Stronger recovery can create a floor. Corollary 4.2 obtains the same threshold for a no-short inventory budget using a separate wealth inequality.

## 02:40 • Two lower closes

With $p=0,K=2$ and rolling ±25% limits, [paired_cycles.py](../paired_cycles.py) buys the target up to 1.10. A small excursion above that level followed by a sale brings the price back to 1.10 with positive net purchases $J$. The inset magnifies the first three cycles using their actual price samples.

Choose amplitude so $B_0+88J=D_1+D_2$, where $D_1,D_2$ fund the two final sales. The target closes at $3/4$ and $9/16$. Its dollar ledger closes, as does its partner's. The time axis allocates screen space by stage. Five disjoint pairs give five double closes. If all ten closed at $3/4$ the first day, the next ceiling would be $15/16<1$. Recovery would then prevent the aggregate decrease required for another universal lower close. Thus $5\le k^*\le9$.

This footage is a numerical replay of the analytical pairing construction in §4.2 and Appendix F.3. The manuscript also supplies a separate interval-verified nine-excursion witness with index loss above 16%. Its index result is specific to that witness.

## 02:54 • Distance to crisis

The opening line in this scene represents the minimization over feasible continuations. Here the target has full coverage, log loss of at least 2 bp on each asset, and final dollar closure. The remaining distance is the infimum of further paired turnover reaching that set under the model and constraints of §7.

Return to three assets at $p=K=1$, now with sequential 2¢ orders. After eight transfers the balances are $(0,+2,-2)$ cents. One cent transferred reduces absolute imbalance by at most two cents. Hence the necessary remaining turnover is at least $\tfrac12\sum_i|X_i|=2$ cents. Selling B to buy C for exactly 2¢ closes all ledgers and yields terminal log losses of about 4.07, 3.77 and 3.47 bp. The sufficient and necessary amounts agree. Distance after eight trades is 2¢ and after nine is zero.

The 3.77 bp loss for B comes from sequential execution. The earlier 2.40 bp loss comes from overlapping orders. Distance measures conditional reachability in units of turnover.

### Same prices, different distances in EP07

The second half of EP07 is a new [model illustration](../contrast.py) of [§7](../../paper/paper.pdf#page=18). The two prefixes share a deadline, the same 2 log bp target for all three assets, $p=K=1$, positive remaining time and no binding resource caps. Prices start at one. Paired turnover is measured in normalized dollars.

The left market waits. In the right market, $A$ funds a purchase of $B$ for $h=0.60$. The two prices become $e^{-h}$ and $2-e^{-h}$. Reverse the transfer for exactly $r=\log(2-e^{-h})$ dollars. The price of $B$ becomes $(2-e^{-h})e^{-r}=1$. Their sum remains two, so $A$ also returns to one. The third asset never traded. Both snapshots therefore have identical prices at the same time.

The left market can execute the nine-trade path in Table S1 for 18¢. The right market has balances $(-(h-r),h-r,0)$. Closure alone requires at least $h-r$ dollars, about 22.76¢. A mirrored two-trade block followed by the nine transfers proves the right distance is finite. Hence

$$\mathfrak D_{\mathrm L}\le 0.18 < 0.22 < h-r\le \mathfrak D_{\mathrm R}.$$

These are separated bounds. The exact 2¢ result earlier in the episode belongs to a different state.
