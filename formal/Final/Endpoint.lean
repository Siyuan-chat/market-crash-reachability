import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Endpoint consequences of the integrated identities. All arrays are
indexed by the same finite set of assets. The coverage count k is fixed
before evaluating the mean and the rank threshold. -/

namespace Final.Endpoint

variable {N : ℕ}

/-- The share-round-trip implication of the cost identity, asset by asset. -/
theorem share_cost {F X Δθ E D : ℝ} (book : X = F * Δθ + E + D)
    (shares : Δθ = 0) (energy : 0 ≤ E) (dissipation : 0 ≤ D) :
    0 ≤ X ∧ (X = 0 ↔ E = 0 ∧ D = 0) := by
  rw [shares, mul_zero, zero_add] at book
  constructor
  · linarith
  · constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      linarith

/-- Cash change plus benchmark-valued share change plus energy change. -/
theorem wealth {F cash : ℝ} (X θ E D : Fin N → ℝ)
    (book : ∀ i, X i = F * θ i + E i + D i)
    (cashFlow : cash = -∑ i, X i) (hd : ∀ i, 0 ≤ D i) :
    cash + F * ∑ i, θ i + ∑ i, E i = -∑ i, D i ∧
    cash + F * ∑ i, θ i + ∑ i, E i ≤ 0 := by
  have hs : ∑ i, X i = F * ∑ i, θ i + ∑ i, E i + ∑ i, D i := by
    simp_rw [book, Finset.sum_add_distrib, Finset.mul_sum]
  have h : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hd i
  constructor <;> linarith

/-- Full nonlinear node test from the transformed price at dollar closure.
A signed deficit can be negative. No clipping is applied. -/
theorem residual {Φ : ℝ → ℝ} (mono : StrictMonoOn Φ (Set.Ioi 0))
    {S target j I : ℝ} (hs : 0 < S) (ht : 0 < target)
    (closed : Φ S = -j - I) :
    S ≤ target ↔ -Φ target - j ≤ I := by
  rw [← mono.le_iff_le hs ht, closed]
  constructor <;> intro h <;> linarith

/-- Coverage and mean loss are separate requirements for the same continuation. -/
def meets (L : Fin N → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  k ≤ (Finset.univ.filter fun i => δ ≤ L i).card ∧ (N : ℝ) * δ ≤ ∑ i, L i

theorem price_iff {S F δ : ℝ} (hs : 0 < S) (hf : 0 < F) :
    δ ≤ Real.log (F / S) ↔ S ≤ F * Real.exp (-δ) := by
  rw [← Real.exp_le_exp, Real.exp_log (div_pos hf hs), Real.exp_neg, ← div_eq_mul_inv]
  rw [le_div_iff₀ hs, le_div_iff₀ (Real.exp_pos δ), mul_comm]

theorem residual_criterion {F δ : ℝ} {Φ : ℝ → ℝ} (k : ℕ)
    (mono : StrictMonoOn Φ (Set.Ioi 0)) (hf : 0 < F)
    (S j I : Fin N → ℝ) (hs : ∀ i, 0 < S i)
    (closed : ∀ i, Φ (S i) = -j i - I i) :
    meets (fun i => Real.log (F / S i)) k δ ↔
      k ≤ (Finset.univ.filter fun i => -Φ (F * Real.exp (-δ)) - j i ≤ I i).card ∧
      (N : ℝ) * δ ≤ ∑ i, Real.log (F / S i) := by
  have iffNode (i : Fin N) : δ ≤ Real.log (F / S i) ↔
      -Φ (F * Real.exp (-δ)) - j i ≤ I i :=
    (price_iff (hs i) hf).trans
      (residual mono (hs i) (mul_pos hf (Real.exp_pos _)) (closed i))
  unfold meets
  simp_rw [iffNode]

/-- A pointwise loss envelope controls both tests, even with ties. -/
theorem monotone {L U : Fin N → ℝ} {k : ℕ} {δ : ℝ}
    (bound : ∀ i, L i ≤ U i) (h : meets L k δ) : meets U k δ := by
  refine ⟨h.1.trans (Finset.card_le_card ?_),
    h.2.trans (Finset.sum_le_sum fun i _ => bound i)⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans (bound i)⟩

theorem exclude {Path : Type*} {L : Path → Fin N → ℝ} {U : Fin N → ℝ}
    {cost : Path → ℝ} {k : ℕ} {δ B : ℝ}
    (envelope : ∀ z, cost z ≤ B → ∀ i, L z i ≤ U i) (fail : ¬meets U k δ) :
    ∀ z, meets (L z) k δ → B < cost z := by
  intro z hit
  exact lt_of_not_ge fun h => fail (monotone (envelope z h) hit)

end Final.Endpoint
