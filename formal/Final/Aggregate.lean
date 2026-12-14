import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Full-coverage ceiling for the power-law model. The input is the integrated
balance in completed time. No differentiability of the activity clocks is used. -/

open MeasureTheory Set
namespace Final.Aggregate

variable {N : ℕ}

noncomputable def total (ν : ℝ) (x : Fin N → ℝ) : ℝ := ∑ i, x i ^ ν

/-- Last contact with the closed superlevel set. The local sign condition
only needs to hold strictly below the barrier, including the right endpoint. -/
theorem barrier {Q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hc : Continuous Q)
    (h0 : 1 ≤ Q 0)
    (rise : ∀ a ∈ Icc 0 T, (∀ s ∈ Ioc a T, Q s < 1) → Q a ≤ Q T) :
    1 ≤ Q T := by
  have compact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).inter_right
    (isClosed_le (continuous_const (y := (1 : ℝ))) hc)
  obtain ⟨a, ha, last⟩ := compact.exists_isGreatest ⟨0, ⟨le_rfl, hT⟩, h0⟩
  refine le_trans ha.2 (rise a ha.1 ?_)
  intro s hs
  by_contra! h
  exact (not_le.mpr hs.1) (last ⟨⟨ha.1.1.trans hs.1.le, hs.2⟩, h⟩)

/-- With ν = 2 − p, the right side is ν times the integrated recovery
term after paired dollar transfers cancel in the sum. -/
def Balance (ν K : ℝ) (x : ℝ → Fin N → ℝ) (A : Fin N → Measure ℝ) (T : ℝ) : Prop :=
  ∀ a ∈ Icc 0 T, total ν (x T) - total ν (x a) =
    ν * K * ∑ i, ∫ s in Ioc a T, (x s i) ^ (ν - 1) * (1 - x s i) ∂(A i)

theorem aggregate_floor [NeZero N] {ν K T : ℝ} {x : ℝ → Fin N → ℝ}
    {A : Fin N → Measure ℝ} (hν : 0 < ν) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hx : ∀ i, Continuous fun t => x t i) (init : ∀ i, x 0 i = 1)
    (pos : ∀ t ∈ Icc 0 T, ∀ i, 0 < x t i) (law : Balance ν K x A T) :
    1 ≤ total ν (x T) := by
  refine barrier (Q := fun t => total ν (x t)) hT ?_ ?_ ?_
  · exact continuous_finset_sum _ fun i _ => (Real.continuous_rpow_const hν.le).comp (hx i)
  · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    simpa [total, init] using hn
  · intro a ha below
    apply sub_nonneg.mp
    rw [law a ha]
    refine mul_nonneg (mul_nonneg hν.le hK) (Finset.sum_nonneg fun i _ => ?_)
    apply setIntegral_nonneg measurableSet_Ioc
    intro s hs
    have hp := pos s ⟨ha.1.trans hs.1.le, hs.2⟩
    have hi : (x s i) ^ ν ≤ total ν (x s) :=
      Finset.single_le_sum (f := fun j => (x s j) ^ ν)
        (fun j _ => Real.rpow_nonneg (hp j).le _) (Finset.mem_univ i)
    have bound : x s i ≤ 1 := by
      by_contra! h
      exact (not_le.mpr (hi.trans_lt (below s hs))) (Real.one_le_rpow h.le hν.le)
    exact mul_nonneg (Real.rpow_nonneg (hp i).le _) (sub_nonneg.mpr bound)

/-- This bounds a common loss, with no upper bound asserted for one asset. -/
theorem common_loss [NeZero N] {ν δ : ℝ} {x : Fin N → ℝ}
    (hν : 0 < ν) (pos : ∀ i, 0 < x i) (floor : 1 ≤ total ν x)
    (loss : ∀ i, x i ≤ Real.exp (-δ)) : δ ≤ Real.log N / ν := by
  have hsum : 1 ≤ (N : ℝ) * Real.exp (-δ * ν) := calc
    1 ≤ total ν x := floor
    _ ≤ ∑ _i : Fin N, Real.exp (-δ) ^ ν :=
      Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (pos i).le (loss i) hν.le
    _ = _ := by rw [Real.exp_mul]; simp
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hlog := Real.log_le_log zero_lt_one hsum
  rw [Real.log_one, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact (le_div_iff₀ hν).mpr (by linarith)

/-- No market-wide double lower close under a rolling symmetric band.
The integrated potential comparison is required only if the second-session
ceiling lies below the benchmark. -/
theorem rolling_exclusion [NeZero N] {F ℓ : ℝ} (hF : 0 < F) (hl : 0 < ℓ)
    (hu : ℓ < 1) (Φ : ℝ → ℝ) (hΦ : StrictMonoOn Φ (Ioi 0))
    (close : Fin N → ℝ)
    (balance : (1 + ℓ) * ((1 - ℓ) * F) < F →
      (∑ _i : Fin N, Φ ((1 - ℓ) * F)) ≤ ∑ i, Φ (close i)) :
    ¬ ∀ i, close i = (1 - ℓ) * ((1 - ℓ) * F) := by
  intro h
  have hopen := mul_pos (sub_pos.mpr hu) hF
  have band : (1 + ℓ) * ((1 - ℓ) * F) < F := by
    nlinarith [mul_pos (mul_pos hl hl) hF]
  apply not_lt.mpr (balance band)
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  rw [h i]
  exact hΦ (mul_pos (sub_pos.mpr hu) hopen) hopen (mul_lt_of_lt_one_left hopen (by linarith))

end Final.Aggregate
