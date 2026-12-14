import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed trial on one retained direction and its completed penalty square. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
namespace ShiftedPenalty

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The original trial lower form along one direction. The two outputs are `B` and `V = K B`. -/
noncomputable def fixedTrialLower (d : ℝ) (B V : E) : ℝ :=
  d - 2 * (7 / 4) * ‖B‖ ^ 2 + (7 / 4) ^ 2 * inner ℝ B V -
    200 * ‖B - (7 / 4 : ℝ) • V‖ ^ 2

noncomputable def shiftedResidual (B V : E) : E :=
  (1607 / 1600 : ℝ) • B - (7 / 4 : ℝ) • V

theorem shifted_residual_eq_add (B V : E) :
    shiftedResidual B V = (B - (7 / 4 : ℝ) • V) + (7 / 1600 : ℝ) • B := by
  rw [shiftedResidual, show (1607 / 1600 : ℝ) = 1 + 7 / 1600 by norm_num, add_smul, one_smul]
  abel

theorem fixed_trial_complete_square (d : ℝ) (B V : E) :
    fixedTrialLower d B V =
      d - (22351 / 12800) * ‖B‖ ^ 2 - 200 * ‖shiftedResidual B V‖ ^ 2 := by
  simp only [fixedTrialLower, shiftedResidual, norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The three pointwise targets suffice for the shifted sign with a positive reserve. -/
theorem direct_floor {R : Type*} [NormedAddCommGroup R] {x : R} {d : ℝ} {B V : E}
    (hd : (69 / 500) * ‖x‖ ^ 2 ≤ d) (hB : ‖B‖ ≤ (3 / 20) * ‖x‖)
    (hShift : ‖shiftedResidual B V‖ ≤ (231 / 10000) * ‖x‖) :
    (254609 / 128000000) * ‖x‖ ^ 2 ≤ fixedTrialLower d B V + ‖x‖ ^ 2 / 100 := by
  rw [fixed_trial_complete_square]
  have hBSq := (sq_le_sq₀ (norm_nonneg B) (by positivity)).mpr hB
  have hShiftSq := (sq_le_sq₀ (norm_nonneg (shiftedResidual B V)) (by positivity)).mpr hShift
  nlinarith only [hd, hBSq, hShiftSq]

/-- Substituting the original residual gives equality at the inclusive sign threshold
on a unit retained direction. The true fixed trial is strictly below the threshold. -/
theorem raw_residual_substitution_fails :
    let B : ℝ := 1 / 10
    let V : ℝ := (4 / 7) * B
    let d : ℝ := (22351 / 12800) * B ^ 2 - 1 / 100
    let r := B - (7 / 4 : ℝ) • V
    r = 0 ∧ shiftedResidual B V = 7 / 16000 ∧
      d - (22351 / 12800) * ‖B‖ ^ 2 - 200 * ‖r‖ ^ 2 + 1 / 100 = 0 ∧
      fixedTrialLower d B V + 1 / 100 < 0 := by
  intro B V d r
  have hRaw : r = 0 := by norm_num [r, B, V, smul_eq_mul]
  have hShift : shiftedResidual B V = 7 / 16000 := by
    norm_num [shiftedResidual, B, V, smul_eq_mul]
  refine ⟨hRaw, hShift, ?_, ?_⟩
  · rw [hRaw]
    norm_num [d, B, Real.norm_eq_abs]
  · rw [fixed_trial_complete_square, hShift]
    norm_num [d, B, Real.norm_eq_abs]

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ShiftedPenalty.fixed_trial_complete_square' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_trial_complete_square

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ShiftedPenalty.direct_floor' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direct_floor

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ShiftedPenalty.raw_residual_substitution_fails' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_residual_substitution_fails

end ShiftedPenalty
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
