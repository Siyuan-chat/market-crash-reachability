import Mathlib.Data.ENNReal.Real

/-!
# Minimum future turnover

Fix the current state, target and rules. An element of `Path` is an admissible continuation
that reaches the target, before the future turnover cap is imposed. This type can be empty.
Every individual cost is finite. The value takes values in the extended nonnegative reals.

For a split at an allowed intermediate time, `Suffix p` depends on the prefix. This lets
the admissible suffixes depend on all remaining resources and session rules.
The Bellman theorem assumes splitting, concatenation and cost additivity explicitly.
-/

open scoped NNReal ENNReal

namespace Final.Distance

variable {Path : Type*} (cost : Path → ℝ≥0)

/-- The uncapped infimum over successful paths. -/
noncomputable def distance : ℝ≥0∞ := ⨅ z, (cost z : ℝ≥0∞)

/-- A finite cap is imposed only after the class of successful paths has been fixed. -/
def feasible (budget : ℝ≥0) : Prop := ∃ z, cost z ≤ budget

/-- Any certified path gives an upper bound. -/
theorem witness_bound (z : Path) : distance cost ≤ (cost z : ℝ≥0∞) :=
  iInf_le (fun w => (cost w : ℝ≥0∞)) z

/-- A uniform resource bound and one certified path bracket the threshold. -/
theorem bracket {L : ℝ≥0∞} (lower : ∀ z, L ≤ (cost z : ℝ≥0∞)) (witness : Path) :
    L ≤ distance cost ∧ distance cost ≤ (cost witness : ℝ≥0∞) :=
  ⟨le_iInf lower, witness_bound cost witness⟩

/-- Infinity is equivalent to infeasibility even without a turnover cap. -/
theorem infinite_iff_empty : distance cost = ∞ ↔ IsEmpty Path := by
  constructor
  · intro h
    refine ⟨fun z => ?_⟩
    exact ENNReal.coe_ne_top (top_unique (h ▸ witness_bound cost z : ∞ ≤ (cost z : ℝ≥0∞)))
  · intro h
    exact iInf_of_empty (fun z => (cost z : ℝ≥0∞))

theorem budget_below_excludes {B : ℝ≥0} (h : (B : ℝ≥0∞) < distance cost) :
    ¬ feasible cost B := by
  rintro ⟨z, hz⟩
  exact not_le_of_gt h ((witness_bound cost z).trans (ENNReal.coe_le_coe.mpr hz))

/-- Above the threshold there is even a witness with slack. -/
theorem strict_budget_iff {B : ℝ≥0} :
    distance cost < (B : ℝ≥0∞) ↔ ∃ z, cost z < B := by
  simp only [distance, iInf_lt_iff, ENNReal.coe_lt_coe]

theorem budget_above_permits {B : ℝ≥0} (h : distance cost < (B : ℝ≥0∞)) :
    feasible cost B := by
  obtain ⟨z, hz⟩ := (strict_budget_iff cost).mp h
  exact ⟨z, hz.le⟩

/-- At equality the budget must be attained, and attainment is sufficient. -/
theorem threshold_iff_attained {B : ℝ≥0} (h : distance cost = (B : ℝ≥0∞)) :
    feasible cost B ↔ ∃ z, cost z = B := by
  constructor
  · rintro ⟨z, hz⟩
    have low := witness_bound cost z
    rw [h] at low
    exact ⟨z, le_antisymm hz (ENNReal.coe_le_coe.mp low)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.le⟩

/-- An abstract open ray of possible costs exhibits nonattainment at any finite threshold.
This is an order-theoretic example, with no claim of realization in a market model. -/
theorem open_ray_nonattainment (B : ℝ≥0) :
    distance (fun z : {x : ℝ≥0 // B < x} => z.val) = (B : ℝ≥0∞) ∧
    ¬ feasible (fun z : {x : ℝ≥0 // B < x} => z.val) B := by
  constructor
  · apply le_antisymm
    · apply le_of_forall_gt_imp_ge_of_dense
      intro r hr
      obtain ⟨x, hx, hxr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
      exact (witness_bound (fun z : {y : ℝ≥0 // B < y} => z.val)
        ⟨x, ENNReal.coe_lt_coe.mp hx⟩).trans hxr.le
    · exact le_iInf fun z => ENNReal.coe_le_coe.mpr z.property.le
  · rintro ⟨z, hz⟩
    exact not_le_of_gt z.property hz

/-- The initial distance equals the critical turnover whenever the two path descriptions
correspond bijectively and preserve the turnover objective. -/
theorem initial_distance {Initial : Type*} (turnover : Initial → ℝ≥0)
    (identify : Path ≃ Initial) (preserve : ∀ z, cost z = turnover (identify z)) :
    distance cost = distance turnover := by
  apply le_antisymm
  · refine le_iInf fun w => ?_
    obtain ⟨z, rfl⟩ := identify.surjective w
    rw [← preserve]
    exact witness_bound cost z
  · refine le_iInf fun z => ?_
    rw [preserve]
    exact witness_bound turnover (identify z)

/-- Zero distance provides arbitrarily cheap witnesses, without assuming a zero-cost one. -/
theorem arbitrarily_cheap (h : distance cost = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ z, cost z < ε := by
  apply (strict_budget_iff cost).mp
  rw [h, ← ENNReal.coe_zero]
  exact ENNReal.coe_lt_coe.mpr hε

/-- Zero distance at a state where idling is allowed.

`ledger i` is the absolute outstanding dollar balance, `current` and `terminal z` are
the present and final crisis scores. The market-specific first-exit estimate and
continuity enter through `stable`, a one-sided small-turnover condition. The idle
hypothesis includes compliance with all outstanding resource and session constraints. -/
theorem zero_iff_closed_target {Asset : Type*} (ledger : Asset → ℝ≥0)
    (current target : ℝ) (terminal : Path → ℝ)
    (closure : ∀ z i, ledger i ≤ cost z)
    (reaches : ∀ z, target ≤ terminal z)
    (stable : ∀ level : ℝ, current < level → ∃ η : ℝ≥0, 0 < η ∧
      ∀ z, cost z < η → terminal z < level)
    (idle : (∀ i, ledger i = 0) → target ≤ current → ∃ z, cost z = 0) :
    distance cost = 0 ↔ (∀ i, ledger i = 0) ∧ target ≤ current := by
  constructor
  · intro h
    constructor
    · intro i
      apply le_antisymm _ (zero_le _)
      by_contra! positive
      obtain ⟨z, hz⟩ := arbitrarily_cheap cost h positive
      exact not_le_of_gt hz (closure z i)
    · by_contra! short
      obtain ⟨η, hη, control⟩ := stable target short
      obtain ⟨z, hz⟩ := arbitrarily_cheap cost h hη
      exact not_le_of_gt (control z hz) (reaches z)
  · rintro ⟨closed, met⟩
    obtain ⟨z, hz⟩ := idle closed met
    have upper := witness_bound cost z
    rw [hz, ENNReal.coe_zero] at upper
    exact le_antisymm upper (zero_le _)

section Bellman

variable {Prefix : Type*} {Suffix : Prefix → Type*}
    (spent : Prefix → ℝ≥0) (remaining : ∀ p, Suffix p → ℝ≥0)

/-- Every prefix offers an upper bound using its suffix infimum. This holds even when
no suffix minimizes cost or the prefix leaves no successful continuation. -/
theorem prefix_bound (joinPath : ∀ p, Suffix p → Path)
    (additive : ∀ p s, cost (joinPath p s) = spent p + remaining p s) (p : Prefix) :
    distance cost ≤ (spent p : ℝ≥0∞) + distance (remaining p) := by
  unfold distance
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [← ENNReal.coe_add, ← additive]
  exact witness_bound cost (joinPath p s)

/-- Dynamic consistency at an admissible split. No minimizer, compactness, or nonempty
path assumption is needed. Splitting and joining need only preserve the costs. -/
theorem bellman (splitPath : Path → Σ p, Suffix p) (joinPath : ∀ p, Suffix p → Path)
    (split_cost : ∀ z, cost z = spent (splitPath z).1 +
      remaining (splitPath z).1 (splitPath z).2)
    (join_cost : ∀ p s, cost (joinPath p s) = spent p + remaining p s) :
    distance cost = ⨅ p, (spent p : ℝ≥0∞) + distance (remaining p) := by
  apply le_antisymm
  · exact le_iInf (prefix_bound cost spent remaining joinPath join_cost)
  · refine le_iInf fun z => ?_
    rw [split_cost z, ENNReal.coe_add]
    exact (iInf_le (fun p => (spent p : ℝ≥0∞) + distance (remaining p))
      (splitPath z).1).trans
      (add_le_add le_rfl (witness_bound (remaining (splitPath z).1) (splitPath z).2))

end Bellman

end Final.Distance
