# Verification programs

For **V22-R7 Final**, start with the [current checker](../submission/v22-triple-crash-criteria/check_v22.py) and [evidence guide](../docs/RESULTS_AND_EVIDENCE.md). The [film checks](../video/verification.json) cover animation data, numerical replays and the separate interval construction.

## Earlier verification programs

Choose the model before choosing a program. Both V16 and V20 include a five-asset example with two consecutive lower-limit closes. The two paths have different recovery laws and rate schedules.

| Target | Evidence | Files |
|---|---|---|
| V20, Constructions I and II | Exact arithmetic checks selected inequalities used by the analytical proofs. The low-budget reconstructions in Figure 3 and Figure 4 remain numerical. | [Inequality checker](../research/v19-activity-recovery/certify_gate2_explicit.py) · [Proof notes](../research/README.md) |
| V20, Construction III | Two internal interval methods verify one path under rolling ±25% limits. The maximum possible breadth remains open. | [Archived interval program](https://github.com/Siyuan-chat/market-crash-reachability/blob/c6776fc05221fdb3e591ecf4dff841d0bc303966/verification/activity_driven/certify_five_targets.py) · [Independent rational-grid implementation](../research/v19-activity-recovery/verify_c1_independent_rational.py) |
| V16 | Earlier five-target certificate and numerical cross-check | [Program](two_day_25pct_five_assets.py) · [Audit](audit_two_day_25pct.py) · [Scope](../docs/TWO_DAY_25PCT_FIVE_TARGET_CERTIFICATE.md) |
| V14-R1 | Reconstruct analytic primitives and check numerical residuals | [A1 and A2](twin_ten_asset_benchmarks.py) · [Fixtures](../data/twin_ten_asset_benchmarks.json) |
| V14 | Fixed-control loss and breadth certificates | [Protocol and verifier](loss_breadth/README.md) · [Scope](../docs/V14_LOSS_BREADTH_CERTIFICATE_SCOPE.md) |
| Original baseline | Regenerate or inspect the 80,000-step certificate | [Interval program](certify_streak_interval.py) · [Stored result](../data/certificates/final_interval_certificate.json) · [Consistency check](verify_consistency.py) |

Run with Python assertions enabled. See [commands by edition](../REPRODUCE.md), [claim boundaries](../docs/RESULTS_AND_EVIDENCE.md) and [Lean coverage](../formal/README.md).
