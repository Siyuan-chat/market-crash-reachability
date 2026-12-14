# Ten-asset paths in the film

[R7 Final](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex)
at commit `856da42` gives the constructions and distinguishes their evidence
in lines 2537–2615. [global_paths.py](global_paths.py) recomputes the curves
from the equations. Its drawing samples use floating-point arithmetic.

## Arrays and units

`halving()`, `severe(q)` and `rolling()` return dictionaries. The row
`prices[j]` lists ten prices divided by the fixed benchmark at calendar time
`t[j]`. All three examples use $F=\eta=1$ and $p=0$. The time grids include
every transition. Use the time coordinates when revealing a trajectory.

- `M` counts paired dollar turnover once per transfer. `ledger_max` is the
  largest absolute terminal net dollar balance in this replay.
- `max_sales` is the largest cumulative gross sale across assets in shares.
  `rate_max` for the rolling schedule bounds gross shares per unit time.
- `G` is the terminal geometric price index. `crisis` is the smaller of
  `mean_loss` and `coverage_loss`, both measured in natural log units.

## Numerical halving and severe loss trials

The first two paths use class $\mathsf C_0$ on the complete graph. Lines
1930–1996 and 2145–2177 give the radial equations and smoothing construction.
For each trial, solve jointly for the direction parameter $b$ and the
internal cut times. Interpolate the squared directions $Y_i$ over each ramp.
The calculation integrates

$$
x_i=R\sqrt{Y_i},\qquad
\dot R=\rho\left(\sum_i\sqrt{Y_i}-R\right),\qquad R(0)=\sqrt{10}.
$$

Set the differences between adjacent target ledgers to zero. For halving,
also set the common terminal price to $1/2$. For nine targets, set the
compensator ledger to zero. The terminal net dollars and gross shares sold
are evaluated from

$$
X_i(T)=\tfrac12(x_i(T)^2-1)+\rho\int_0^T x_i(x_i-1)\,dt,
\qquad
H_i^-=\tfrac12\left[1-x_i(T)+\int_0^T
\left(\frac{a_0}{x_i}-\rho(x_i-1)\right)dt\right].
$$

The numerical choices $h=0.2$ for trial I and $c=0.001$ for trial II
are recorded in the [repository parameter log](../research/v19-activity-recovery/GATE0_BASELINE_FREEZE_2026-11-05.md#L26-L27).
The comparison uses the final paper's table in lines 2591–2601.
Recomputed residuals depend on the solver. They give no exact root certificate.

| Trial | Target count | Target close | Compensator close | Crisis score | Maximum gross shares sold |
| --- | ---: | ---: | ---: | ---: | ---: |
| I | 10 | 0.500000 | — | 0.69315 | 6,724.54 |
| II, $q=10^{-2}$ | 9 | 0.0106333 | 1.062853 | 4.08329 | 698,769.15 |
| II, $q=10^{-4}$ | 9 | 0.000106274 | 1.062736 | 8.22846 | 703,402.95 |
| II, $q=10^{-8}$ | 9 | $1.062735\times10^{-8}$ | 1.062735 | 16.51777 | Omitted |

Trial I uses $T=40$, $K=1/75$ and $M=6000$. Trial II uses $T=4$,
$K=0.002$ and $M=10000$. In II the first nine assets are targets. The
last sample has $x_i(T)=qR(T)$ on those assets. The paper reports unstable
share quadrature at $q=10^{-8}$, so the corresponding sales fields are null.

The **analytical existence proofs** use separate parameters. Exact halving
in lines 1951–1966 uses $K=4\times10^{-18}$, $T=40$, $M=2\times10^{19}$
and $H_i^-<10^{20}$. Arbitrarily large loss at 90% coverage in lines
1972–1996 uses $K=10^{-17}$, $T=200$, $M=10^{20}$ and
$H_i^-<3\times10^{24}$. The latter theorem fixes resources as the target
severity varies. Both budgets are conservative sufficient conditions.

## Two sessions with rolling limits

The replay uses the interval-checked $\mathsf C_1$ schedule in lines
2332–2378. Five pairs run concurrently through the first 19 legs.
Assets 0–4 are targets and 5–9 are compensators. The five compensators
then transfer 0.04 dollars each in a directed cycle, one edge at a time.
The first close occurs at $t=20$. Its row appears twice so that
`lower` and `upper` reset at fixed prices to 75% and 125% of each
asset's own close. The fixed benchmark stays at one.

The target closes are exactly $3/4$ and $9/16$ in the theorem. The last
target sale ends near $t=30.51135$. The compensator cycle continues
until $t=40$. The replay inverts the two scalar primitives on each leg,
using the midpoint of the published bracket for the common excursion level.
It gives $M\approx11.261626$ and $G\approx0.828795$. The **exact root**
has closed ledgers, $M<11.261627$, $G<0.84$, gross share rates below
0.133 and cumulative sales below two shares per asset.

The **analytical matching theorem** in lines 716–733 and 2083–2134 uses
a different schedule. Together with the obstruction in lines 1152–1162
it puts the largest possible number of two-time lower closes between
five and nine for the ten-asset complete market without a fixed budget.
The maximum remains open.

## Reproduction

From the repository root, run with Python 3 and NumPy.

```sh
python -B video/global_paths.py --check-interval
```

The numerical checks compare 64- and 96-node quadrature, the published
trial values, sampled net rates, both sessions' bands and terminal balances.
The optional flag also runs the [rational checker](../research/v19-activity-recovery/verify_c1_independent_rational.py)
from line 2376 with assertions enabled and its certificate held in memory.
The checker brackets the root and bounds the entire schedule. The replay
comparison allows $10^{-13}$ rounding tolerance for amounts and prices at
the 19 pair endpoints and for the five final compensator prices.
The paper's other checker is linked to a historical commit at line 2367.
The full film check also runs the [pinned first implementation](support/certify_five_targets.py) via [witness.py](witness.py).
