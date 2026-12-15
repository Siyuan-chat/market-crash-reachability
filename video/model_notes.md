# Three-asset calculations in the film

The [final manuscript](../paper/paper.pdf) gives the price law and the
triangular execution. The [manuscript checks](../paper/verify_manuscript.py)
supply the ordered edge list, an exact rational area calculation and an
independent Runge–Kutta solver for comparison with [model.py](model.py).

## The common example

[Supplement S1.5](../paper/paper.pdf#page=61) sets $p=K=1$, $z=0.02$, $M=9z=0.18$, full coverage and
$\delta=0.0002$ for the triangular sequence in [equation (3.7)](../paper/paper.pdf#page=7).
Each arrow points from seller to buyer. Read the following sequence left to right.

$$
a \to b,\ b \to c,\ c \to a,\ b \to c,\ c \to a,\ a \to b,\ c \to a,\ a \to b,\ b \to c .
$$

For the reverse order, read the sequence right to left and keep each arrow intact.
All three assets buy and sell $3z$ each. The terminal signed ledger is zero,
and the gross activity per asset is $6z$ in both orders. These are dollar
equalities. Share amounts depend on the executed prices.

## Arrays and units

`triangle(reverse=False, z=0.02, samples=60)` uses one row at the origin and
60 subintervals per leg by default. Prefix $k$ ends at row $60k$. Columns
0, 1, 2 correspond to $a,b,c$. The clock measures cumulative paired turnover
and uses the [turnover clock in §2.1](../paper/paper.pdf#page=3).

| Key | Meaning |
| --- | --- |
| step, m | Elapsed legs and paired turnover in units of $D_F$ |
| X, A | Signed and gross dollars divided by $D_F$ |
| area | Cumulative $\int X_i\,dA_i$ in units of $D_F^2$ |
| price, y | $x_i=S_i/F$ and $y_i=x_i-1$ |
| J | $X_i-y_i$ in normalized units |
| loss, bp | $-\log(x_i)$ and $10^4[-\log(x_i)]$ |
| leading_bp | Signed quadratic approximation to each terminal log loss in basis points |

On an incident leg with local amount $h$ and direction $\sigma\in\{-1,+1\}$,
the exact flow and area increment are

$$
y(h)=e^{-h}y(0)+\sigma(1-e^{-h}),\qquad
\Delta\mathcal P(h)=hX(0)+\sigma h^2/2 .
$$

An inactive asset stays fixed. Price and area are evaluated at each sample
from the start of the leg. The area identity is exact for every transfer size.
The [small-turnover expansion (3.6)](../paper/paper.pdf#page=7) describes terminal log losses at dollar closure.
[Corollary C.4](../paper/paper.pdf#page=29) gives the effect of reversing the trade order for sufficiently small trades.

| Order | Exact area per asset | Leading log loss (bp) | Evaluated log losses for a, b, c (bp) |
| --- | ---: | ---: | --- |
| Forward | $+z^2$ | +4 | +4.06947, +3.77392, +3.46633 |
| Reversed | $-z^2$ | −4 | −3.46513, −3.77250, −4.06781 |

`scaling(n=121)` evaluates both orders at logarithmically spaced turnovers
from 0.0018 through 0.18. The positive reference curve is $10^4(M/9)^2$.
Negate it to compare with the reversed losses. This sweep illustrates one
fixed path family, without optimizing over histories.

## Remaining turnover

`distance()` evaluates the forward witness at every completed prefix.
The [distance in §7](../paper/paper.pdf#page=18) is the infimum over admissible continuations that close the
ledgers and reach the target. A budget equal to an infimum requires a
separate attainment argument. Here the prescribed suffix costs
$M_w=(9-k)z$, so it supplies an upper bound. At prefix 8 closure already
requires $z$. At prefix 9 the target is reached and the remaining cost is zero.

For each trial budget $B$, the activity envelope in $y$ is
$[\min(y_i,0)-B,\max(y_i,0)+B]$. The code evaluates all three recovery
bounds including the positive-part tent integral. Full coverage reduces
the loss criterion to the minimum component. The initial exclusion
threshold is $2\sqrt{1-e^{-\delta}}$, and bisection handles intermediate
prefixes. The resource bound uses $D_-(s)=s$ in these units. See
[Theorem 7.3](../paper/paper.pdf#page=19), the [envelope construction](../paper/paper.pdf#page=34) and [Proposition E.1](../paper/paper.pdf#page=36).

The output includes the closure requirement, exclusion threshold,
resource bound, maximum signed deficit, upper loss ceiling U at the
witness budget, and the combined interval. The field `lower_raw` retains
the numerical lower endpoint. The field `lower` rounds it down to six
decimal places. Prefixes 0, 3, 5, 7, 8 and 9 reproduce [Table S1](../paper/paper.pdf#page=61).
Prefixes 1, 2, 4 and 6 are additional evaluations with the same equations.

## Reproduction

Run `python -B video/model.py` at the repository root with NumPy installed.
The checks cover exact rational unit areas, conservation along the paths,
sample-density independence at leg boundaries, terminal comparisons with
the independent Runge–Kutta solver, Table S1 and the scaling
sweep. Price and bound evaluations use floating point. No interval
certification or global optimum is claimed.
