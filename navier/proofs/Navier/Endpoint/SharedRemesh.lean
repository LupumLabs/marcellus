import Navier.Endpoint.SharedRemesh.Reachability
import Navier.Endpoint.SharedRemesh.Words

/-! Reachability for two nonnegative amount columns under one conservative
transfer with unrestricted cell support. -/

namespace Navier.Endpoint.SharedRemesh

open JointProbeBudget Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

theorem transfer_exists_iff_source_knots {n m : ℕ} {a r : Amount n} {A R : Amount m}
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hR : ∀ i, 0 ≤ R i) :
    (∃ T : Transfer n m, T.matrix *ᵥ a = A ∧ T.matrix *ᵥ r = R) ↔
      (∑ i, a i) = ∑ i, A i ∧ (∑ i, r i) = ∑ i, R i ∧
        ∀ i, 0 < a i → 0 < r i →
          hinge A R (a i / (a i + r i)) ≤ hinge a r (a i / (a i + r i)) := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    exact ⟨(T.preserves_mass a).symm, (T.preserves_mass r).symm, fun _ _ _ => hinge_transfer T a r _⟩
  · rintro ⟨hmassA, hmassR, hknots⟩
    exact transfer_exists_of_hinge ha hr hA hR hmassA hmassR
      (hinge_le_of_source_knots ha hr hA hR hmassA hknots)

private theorem word_knot_iff {n m : ℕ} (a r : Fin (n + 1) → ℕ) (A R : Fin (m + 1) → ℕ)
    {ka kr : ℕ} (hk : 0 < ka + kr) :
    scaledHinge A R ka kr ≤ scaledHinge a r ka kr ↔
      hinge (fun i => A i) (fun i => R i) ((ka : ℝ) / (ka + kr)) ≤
        hinge (fun i => a i) (fun i => r i) ((ka : ℝ) / (ka + kr)) := by
  have hpos : 0 < (ka : ℝ) + kr := by exact_mod_cast hk
  rw [← Nat.cast_le (α := ℝ), cast_scaledHinge A R hk, cast_scaledHinge a r hk, mul_le_mul_iff_right₀ hpos]

/-- The integer comparisons decide existence over real transfer coefficients. -/
theorem checkWords_iff_transfer_exists {n m : ℕ} (a r : Fin (n + 1) → ℕ) (A R : Fin (m + 1) → ℕ) :
    checkWords a r A R = true ↔
      ∃ T : Transfer n m,
        T.matrix *ᵥ (fun i => (a i : ℝ)) = (fun i => (A i : ℝ)) ∧
        T.matrix *ᵥ (fun i => (r i : ℝ)) = (fun i => (R i : ℝ)) := by
  rw [transfer_exists_iff_source_knots (fun i => Nat.cast_nonneg (a i))
    (fun i => Nat.cast_nonneg (r i)) (fun i => Nat.cast_nonneg (A i)) (fun i => Nat.cast_nonneg (R i))]
  simp only [checkWords, decide_eq_true_eq, Nat.cast_pos]
  constructor
  · rintro ⟨hmassA, hmassR, hknots⟩
    refine ⟨by exact_mod_cast hmassA, by exact_mod_cast hmassR, fun i hai hri => ?_⟩
    exact (word_knot_iff a r A R (add_pos hai hri)).mp (hknots i hai hri)
  · rintro ⟨hmassA, hmassR, hknots⟩
    refine ⟨by exact_mod_cast hmassA, by exact_mod_cast hmassR, fun i hai hri => ?_⟩
    exact (word_knot_iff a r A R (add_pos hai hri)).mpr (hknots i hai hri)

namespace Controls

/-- The capped correction preserves both masses and the signed difference.
The old cell `(2, 6)` witnesses an increase at the knot `1/4`. -/
theorem signed_difference_control :
    let a : Fin 2 → ℕ := ![6, 2]
    let r : Fin 2 → ℕ := ![2, 6]
    let A : Fin 2 → ℕ := ![7, 1]
    let R : Fin 2 → ℕ := ![3, 5]
    (∑ i, a i) = ∑ i, A i ∧ (∑ i, r i) = ∑ i, R i ∧
      (∀ i, (a i : ℤ) - r i = (A i : ℤ) - R i) ∧
      scaledHinge a r 2 6 = 32 ∧ scaledHinge A R 2 6 = 36 ∧
      ¬ ∃ T : Transfer 1 1,
        T.matrix *ᵥ (fun i => (a i : ℝ)) = (fun i => (A i : ℝ)) ∧
        T.matrix *ᵥ (fun i => (r i : ℝ)) = (fun i => (R i : ℝ)) := by
  intro a r A R
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have accept := (checkWords_iff_transfer_exists a r A R).mpr h
  have reject : checkWords a r A R = false := by decide
  rw [reject] at accept
  contradiction

theorem rectangular_transfer_control :
    let a : Fin 2 → ℕ := ![6, 2]
    let r : Fin 2 → ℕ := ![2, 6]
    let A : Fin 3 → ℕ := ![3, 4, 1]
    let R : Fin 3 → ℕ := ![1, 4, 3]
    ∃ T : Transfer 1 2,
      T.matrix *ᵥ (fun i => (a i : ℝ)) = (fun i => (A i : ℝ)) ∧
      T.matrix *ᵥ (fun i => (r i : ℝ)) = (fun i => (R i : ℝ)) := by
  intro a r A R
  exact (checkWords_iff_transfer_exists a r A R).mp (by decide)

end Controls

end Navier.Endpoint.SharedRemesh
