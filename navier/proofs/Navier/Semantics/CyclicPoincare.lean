import Navier.Semantics.CyclicDecay

/-!
Exact cyclic Poincaré inequality with the rational gap `16 / n²`.
Parseval follows from finite-character reconstruction; the difference energy
uses the same characters and the already proved wrapped-frequency cosine gap.
All quantities here are exact real or complex values.
-/

namespace Navier.Semantics.CyclicPoincare

open Finset CyclicSpectrum

noncomputable section

variable {n : ℕ} [NeZero n]

/-- Parseval for the unnormalized finite-character coefficients. -/
theorem parseval (q : Fin n → ℝ) :
    (∑ ψ : AddChar (Fin n) ℂ, ‖coefficient ψ q‖ ^ 2) =
      (n : ℝ) * ∑ i, q i ^ 2 := by
  have conjugate (ψ : AddChar (Fin n) ℂ) :
      starRingEnd ℂ (coefficient ψ q) = ∑ i, (q i : ℂ) * ψ (-i) := by
    simp only [coefficient_apply, map_sum, map_mul, Complex.conj_ofReal,
      ψ.map_neg_eq_conj]
  have inverse (i : Fin n) :
      (n : ℂ) * (q i : ℂ) =
        ∑ ψ : AddChar (Fin n) ℂ, coefficient ψ q * ψ (-i) := by
    rw [reconstruct q i, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
  have identity : ((∑ ψ : AddChar (Fin n) ℂ, ‖coefficient ψ q‖ ^ 2 : ℝ) : ℂ) =
      (n : ℂ) * ∑ i, (q i : ℂ) ^ 2 := by
    calc
      _ = ∑ ψ : AddChar (Fin n) ℂ,
          coefficient ψ q * starRingEnd ℂ (coefficient ψ q) := by
        simp only [Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]
      _ = ∑ ψ : AddChar (Fin n) ℂ,
          coefficient ψ q * ∑ i, (q i : ℂ) * ψ (-i) := by
        simp_rw [conjugate]
      _ = ∑ i, (q i : ℂ) *
          ∑ ψ : AddChar (Fin n) ℂ, coefficient ψ q * ψ (-i) := by
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro ψ _
        ring
      _ = (n : ℂ) * ∑ i, (q i : ℂ) ^ 2 := by
        simp_rw [← inverse]
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
  exact_mod_cast identity

/-- The frequency equivalence gives the identical Parseval normalization. -/
theorem parseval_frequencies (q : Fin n → ℝ) :
    (∑ k : Fin n, ‖coefficient (frequency k) q‖ ^ 2) =
      (n : ℝ) * ∑ i, q i ^ 2 := by
  exact (Equiv.sum_comp frequency
    (fun ψ : AddChar (Fin n) ℂ => ‖coefficient ψ q‖ ^ 2)).trans (parseval q)

/-- A forward difference multiplies each character coefficient by its exact
backward character value minus one. -/
theorem coefficient_difference (ψ : AddChar (Fin n) ℂ) (q : Fin n → ℝ) :
    coefficient ψ (fun i => q (finRotate n i) - q i) =
      (ψ (-1) - 1) * coefficient ψ q := by
  have rotated : (∑ i, (q (finRotate n i) : ℂ) * ψ i) =
      ψ (-1) * coefficient ψ q := by
    calc
      _ = ∑ i, (q i : ℂ) * ψ ((finRotate n).symm i) := by
        simpa using (Equiv.sum_comp (finRotate n).symm
          (fun i => (q (finRotate n i) : ℂ) * ψ i)).symm
      _ = _ := by
        simp [finRotate_symm_apply, sub_eq_add_neg, ψ.map_add_eq_mul,
          coefficient_apply, mul_sum, mul_left_comm, mul_comm]
  simp only [coefficient_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  rw [rotated]
  simp only [coefficient_apply]
  ring

/-- The squared modulus of a cyclic difference multiplier is its cosine gap. -/
theorem difference_multiplier_sq (k : Fin n) :
    ‖frequency k (-1) - 1‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * k.val / n)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have unit : Complex.normSq (frequency k (-1)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, (frequency k).norm_apply]
    norm_num
  rw [unit]
  simp only [map_one, mul_one, (frequency k).map_neg_eq_conj,
    Complex.conj_re]
  rw [frequency_one, Complex.exp_ofReal_mul_I_re]
  ring

/-- Parseval for the forward-difference energy, with its exact spectral weights. -/
theorem difference_energy (q : Fin n → ℝ) :
    (n : ℝ) * (∑ i, (q (finRotate n i) - q i) ^ 2) =
      ∑ k : Fin n, 2 * (1 - Real.cos (2 * Real.pi * k.val / n)) *
        ‖coefficient (frequency k) q‖ ^ 2 := by
  rw [← parseval_frequencies (fun i => q (finRotate n i) - q i)]
  apply sum_congr rfl
  intro k _
  rw [coefficient_difference, norm_mul, mul_pow, difference_multiplier_sq]

/-- Every nonconstant integer frequency has the rational spectral gap. -/
theorem frequency_gap_nonzero (k : Fin n) (nonzero : k ≠ 0) :
    16 / (n : ℝ) ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi * k.val / n)) := by
  have distance_min : 1 ≤ distance k := by
    have nonzero_val : k.val ≠ 0 := by
      intro zero
      apply nonzero
      exact Fin.ext zero
    simp only [distance, le_min_iff]
    exact ⟨by omega, by have := k.isLt; omega⟩
  have real_distance : (1 : ℝ) ≤ (distance k : ℝ) := by exact_mod_cast distance_min
  have positive : 0 < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  have gap := (div_le_iff₀ positive).mp (frequency_gap k)
  apply (div_le_iff₀ positive).mpr
  nlinarith [sq_nonneg ((distance k : ℝ) - 1)]

/-- The cyclic gap controls every exact real field of total zero. -/
theorem poincare_of_sum_eq_zero (q : Fin n → ℝ) (zero_sum : ∑ i, q i = 0) :
    (16 / (n : ℝ) ^ 2) * (∑ i, q i ^ 2) ≤
      ∑ i, (q (finRotate n i) - q i) ^ 2 := by
  have zero_coefficient : coefficient (0 : AddChar (Fin n) ℂ) q = 0 := by
    simp only [coefficient_apply, AddChar.zero_apply, mul_one, ← Complex.ofReal_sum,
      zero_sum, Complex.ofReal_zero]
  have per_mode (k : Fin n) :
      (16 / (n : ℝ) ^ 2) * ‖coefficient (frequency k) q‖ ^ 2 ≤
        2 * (1 - Real.cos (2 * Real.pi * k.val / n)) *
          ‖coefficient (frequency k) q‖ ^ 2 := by
    by_cases zero : k = 0
    · rw [zero, frequency_zero, zero_coefficient]
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (frequency_gap_nonzero k zero) (sq_nonneg _)
  have total := sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin n))) => per_mode k)
  rw [← mul_sum, parseval_frequencies, ← difference_energy] at total
  have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply (mul_le_mul_iff_right₀ positive).mp
  simpa only [mul_assoc, mul_left_comm] using total

/-- The requested rational cyclic Poincaré inequality, for every positive
cycle length, after subtracting the exact arithmetic mean. -/
theorem poincare (q : Fin n → ℝ) :
    (16 / (n : ℝ) ^ 2) *
        (∑ i, (q i - (∑ j, q j) / (n : ℝ)) ^ 2) ≤
      ∑ i, (q (finRotate n i) - q i) ^ 2 := by
  have nonzero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have centered_sum : (∑ i, (q i - (∑ j, q j) / (n : ℝ))) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  calc
    _ ≤ ∑ i, ((q (finRotate n i) - (∑ j, q j) / (n : ℝ)) -
        (q i - (∑ j, q j) / (n : ℝ))) ^ 2 :=
      poincare_of_sum_eq_zero (fun i => q i - (∑ j, q j) / (n : ℝ)) centered_sum
    _ = _ := by
      apply sum_congr rfl
      intro i _
      congr 1
      ring

end
end Navier.Semantics.CyclicPoincare

/-- info: 'Navier.Semantics.CyclicPoincare.parseval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.parseval

/-- info: 'Navier.Semantics.CyclicPoincare.parseval_frequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.parseval_frequencies

/-- info: 'Navier.Semantics.CyclicPoincare.coefficient_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.coefficient_difference

/-- info: 'Navier.Semantics.CyclicPoincare.difference_multiplier_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.difference_multiplier_sq

/-- info: 'Navier.Semantics.CyclicPoincare.difference_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.difference_energy

/-- info: 'Navier.Semantics.CyclicPoincare.frequency_gap_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.frequency_gap_nonzero

/-- info: 'Navier.Semantics.CyclicPoincare.poincare_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.poincare_of_sum_eq_zero

/-- info: 'Navier.Semantics.CyclicPoincare.poincare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicPoincare.poincare
