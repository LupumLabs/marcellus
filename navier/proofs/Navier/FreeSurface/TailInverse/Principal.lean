import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A principal correction for a bounded operator on a Banach space.

For the horizontal tail of the travelling-wave problem, work in the endomorphism ring of
the constrained tail state space. Compose the compressed derivative on the left with a
verified flat inverse `R_Q`. The resulting operator is `1 + T + S`, where `T` is the
preconditioned principal part and `S` is the preconditioned lower-order part. If `G` is the
inverse obtained here, the inverse from residuals to states is `G ∘ R_Q`.

An application must construct the complete constrained spaces and the two-sided flat inverse,
identify the split of the continuous derivative (including depth, pressure and boundary
terms), and verify the stated operator-norm bounds on the full horizontal tail. The retained
and unresolved-depth blocks and the nonlinear Newton estimates are separate obligations. -/

open scoped BigOperators

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse

section Ring

variable {R : Type*} [Ring R]

/-- The degree-`j` partial inverse of `1 + T`. -/
def principalCorrection (T : R) (j : ℕ) : R :=
  ∑ a ∈ Finset.range (j + 1), (-T) ^ a

theorem principalCorrection_mul_one_add (T : R) (j : ℕ) :
    principalCorrection T j * (1 + T) = 1 - (-T) ^ (j + 1) := by
  simpa only [principalCorrection, sub_neg_eq_add] using geom_sum_mul_neg (-T) (j + 1)

theorem one_add_mul_principalCorrection (T : R) (j : ℕ) :
    (1 + T) * principalCorrection T j = 1 - (-T) ^ (j + 1) := by
  simpa only [principalCorrection, sub_neg_eq_add] using mul_neg_geom_sum (-T) (j + 1)

theorem principalCorrection_defect (T S : R) (j : ℕ) :
    1 - principalCorrection T j * (1 + T + S) =
      (-T) ^ (j + 1) - principalCorrection T j * S := by
  rw [mul_add, principalCorrection_mul_one_add]
  abel

end Ring

section NormedRing

variable {R : Type*} [NormedRing R]

private theorem norm_neg_pow_eq (T : R) (n : ℕ) : ‖(-T) ^ n‖ = ‖T ^ n‖ := by
  rcases Nat.even_or_odd n with even | odd
  · rw [even.neg_pow]
  · rw [odd.neg_pow, norm_neg]

theorem norm_principalCorrection_defect_le (T S : R) (j : ℕ) :
    ‖1 - principalCorrection T j * (1 + T + S)‖ ≤
      ‖T ^ (j + 1)‖ + ‖principalCorrection T j * S‖ := by
  rw [principalCorrection_defect, ← norm_neg_pow_eq]
  exact norm_sub_le _ _

variable [CompleteSpace R]

/-- A left defect bound yields a bounded two-sided inverse when the preconditioner is a unit. -/
theorem exists_inverse_of_preconditioned_defect (C A : R) {θ : ℝ} (hC : IsUnit C)
    (hdefect : ‖1 - C * A‖ ≤ θ) (hθ : θ < 1) :
    ∃ G : R, G * A = 1 ∧ A * G = 1 ∧ ‖G‖ ≤ ‖C‖ / (1 - θ) := by
  let E : R := 1 - C * A
  let u := Units.oneSub E (hdefect.trans_lt hθ)
  let G : R := (↑u⁻¹ : R) * C
  have hu : (↑u : R) = C * A := by
    change 1 - (1 - C * A) = C * A
    rw [sub_sub_cancel]
  have hleft : G * A = 1 := by
    change (↑u⁻¹ : R) * C * A = 1
    rw [mul_assoc, ← hu, u.inv_mul]
  have hbalance : (1 - E) * G = C := by
    change (↑u : R) * ((↑u⁻¹ : R) * C) = C
    rw [← mul_assoc, u.mul_inv, one_mul]
  have hright : A * G = 1 := hC.mul_left_cancel <| by
    rw [← mul_assoc, mul_one, ← hu]
    exact hbalance
  have hfixed : G = E * G + C := by
    rw [sub_mul, one_mul] at hbalance
    rw [← hbalance]
    abel
  have hbound : ‖G‖ ≤ θ * ‖G‖ + ‖C‖ := calc
    ‖G‖ = ‖E * G + C‖ := congrArg norm hfixed
    _ ≤ ‖E * G‖ + ‖C‖ := norm_add_le _ _
    _ ≤ ‖E‖ * ‖G‖ + ‖C‖ := add_le_add (norm_mul_le _ _) le_rfl
    _ ≤ θ * ‖G‖ + ‖C‖ := add_le_add (mul_le_mul_of_nonneg_right hdefect (norm_nonneg _)) le_rfl
  refine ⟨G, hleft, hright, (le_div_iff₀ (sub_pos.mpr hθ)).mpr ?_⟩
  linarith only [hbound]

theorem isUnit_principalCorrection_of_power (T : R) (j : ℕ)
    (hpower : ‖T ^ (j + 1)‖ < 1) : IsUnit (principalCorrection T j) := by
  have hcomm : Commute (principalCorrection T j) (1 + T) :=
    (principalCorrection_mul_one_add T j).trans (one_add_mul_principalCorrection T j).symm
  have hunit : IsUnit (principalCorrection T j * (1 + T)) := by
    rw [principalCorrection_mul_one_add]
    apply isUnit_one_sub_of_norm_lt_one
    simpa only [norm_neg_pow_eq] using hpower
  exact (hcomm.isUnit_mul_iff.mp hunit).1

/-- A power bound and the corrected lower-order bound certify an inverse of `1 + T + S`. -/
theorem exists_principalCorrectedInverse (T S : R) (j : ℕ) {p lower : ℝ}
    (hpower : ‖T ^ (j + 1)‖ ≤ p) (hlower : ‖principalCorrection T j * S‖ ≤ lower)
    (hcontract : p + lower < 1) :
    ∃ G : R, G * (1 + T + S) = 1 ∧ (1 + T + S) * G = 1 ∧
      ‖G‖ ≤ ‖principalCorrection T j‖ / (1 - (p + lower)) := by
  have hlower_nonneg : 0 ≤ lower := (norm_nonneg _).trans hlower
  have hp : p < 1 := (le_add_of_nonneg_right hlower_nonneg).trans_lt hcontract
  exact exists_inverse_of_preconditioned_defect (principalCorrection T j) (1 + T + S)
    (isUnit_principalCorrection_of_power T j (hpower.trans_lt hp))
    ((norm_principalCorrection_defect_le T S j).trans (add_le_add hpower hlower)) hcontract

end NormedRing

end Navier.FreeSurface.TailInverse
