import Max.Frontiers.ApolarPositiveContact
import Mathlib.Tactic.Positivity

/-! Exact controls for the implications used after a divisibility screen. -/

namespace Max.ApolarDivisibilityRegressions

open MvPolynomial Max.ApolarDivisibility
open scoped Matrix

set_option autoImplicit false

noncomputable section

abbrev Poly := MvPolynomial (Fin 4) ℚ

def energy : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

def split : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem split_symbol : quadraticForm split = (2 : Poly) * X 0 * X 1 := by
  simp [quadraticForm, split, Fin.sum_univ_four, Matrix.cons_val, smul_eq_C_mul]
  ring

private theorem split_apply (p : Poly) :
    quadApply split p = 2 * pderiv 0 (pderiv 1 p) := by
  simp [quadApply_apply, split, Fin.sum_univ_four, Matrix.cons_val, pderiv_comm (1 : Fin 4) 0 p,
    two_mul]

private theorem split_cube : quadApply split (energy ^ 3) = energy * (48 * X 0 * X 1) := by
  rw [split_apply, pderiv_pderiv_cube]
  simp [energy, pderiv_X, ← map_ofNat (C : ℚ →+* Poly)]
  simp only [map_ofNat]
  ring

def separatedMoment : Poly := X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6

/-- A split direction can survive the screen with quotient zero. The same
direction cannot cancel at a nonzero target on the separated moment. -/
theorem zero_quotient_does_not_give_a_target :
    energy ∣ quadApply split separatedMoment ∧
      ∀ K : ℚ, K ≠ 0 → quadApply split (K • energy ^ 3 - separatedMoment) ≠ 0 := by
  have hs : quadApply split separatedMoment = 0 := by
    simp [split_apply, separatedMoment, pderiv_X, ← map_ofNat (C : ℚ →+* Poly)]
  refine ⟨hs ▸ dvd_zero _, fun K hn h => ?_⟩
  rw [map_sub, map_smul, split_cube, hs, sub_zero] at h
  let z : Fin 4 → ℚ := ![1, 1, 0, 0]
  have point := congrArg (eval z) h
  norm_num [energy, smul_eq_C_mul, show z 0 = 1 from rfl, show z 1 = 1 from rfl] at point
  rcases point with hK | impossible
  · exact hn hK
  · nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]

private def perturbation : Poly :=
  9 * X 0 ^ 5 * X 1 + 5 * X 0 ^ 3 * X 1 ^ 3 +
    15 * X 0 ^ 3 * X 1 * (X 2 ^ 2 + X 3 ^ 2)

def transverseMoment : Poly := energy ^ 3 + perturbation

private theorem split_perturbation : quadApply split perturbation = energy * (90 * X 0 ^ 2) := by
  rw [split_apply]
  simp [perturbation, energy, pderiv_X, ← map_ofNat (C : ℚ →+* Poly)]
  simp only [map_ofNat]
  ring

/-- The quotient has both an aligned and a transverse component. Agreement
on the aligned component would suggest K = 1 even though every target fails. -/
theorem transverse_quotient_has_no_common_scalar :
    quadApply split transverseMoment = energy * (48 * X 0 * X 1 + 90 * X 0 ^ 2) ∧
      ∀ K : ℚ, quadApply split (K • energy ^ 3 - transverseMoment) ≠ 0 := by
  have hm : quadApply split transverseMoment = energy * (48 * X 0 * X 1 + 90 * X 0 ^ 2) := by
    rw [transverseMoment, map_add, split_cube, split_perturbation]
    ring
  refine ⟨hm, fun K h => ?_⟩
  rw [map_sub, map_smul, split_cube, hm] at h
  let z : Fin 4 → ℚ := ![1, 0, 0, 0]
  have point := congrArg (eval z) h
  norm_num [energy, smul_eq_C_mul, show z 0 = 1 from rfl, show z 1 = 0 from rfl] at point
  nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]

def flatSextic : MvPolynomial (Fin 4) ℝ := (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) ^ 3

def positiveDirection : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0]

/-- Nonnegative slack with a flat direction permits a nonzero positive
semidefinite annihilator. -/
theorem nonnegative_is_insufficient :
    (∀ p : Fin 4 → ℝ, 0 ≤ eval p flatSextic) ∧
    positiveDirection.PosSemidef ∧ positiveDirection ≠ 0 ∧
    quadApply positiveDirection flatSextic = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    simp only [flatSextic, map_pow, map_add, eval_X]
    positivity
  · rw [positiveDirection, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val]
  · intro zero
    have atZero := congrFun (congrFun zero 0) 0
    norm_num [positiveDirection] at atZero
  · simp [quadApply_apply, positiveDirection, Fin.sum_univ_four, Matrix.cons_val,
      flatSextic, pderiv_X, Pi.single_apply]

end
end Max.ApolarDivisibilityRegressions
