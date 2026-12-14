import Navier.Semantics.FreeSurfaceResidualCompletion

/-! Nonzero physical Q=5 tests and edge cases for complete residual completion. -/

namespace Navier.Semantics.FreeSurfaceResidualRegressions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceResidualCoercivity
open FreeSurfaceResidualCompletion FreeSurfaceModeFamily
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def parameters : FreeSurfacePhysical.Parameters := ⟨1, 1, 1, 1, 1⟩

def point : Point := ⟨parameters, by
  constructor <;> norm_num [parameters, FreeSurfacePhysical.lower, FreeSurfacePhysical.upper]⟩

def frequencyFive : Frequency := ⟨![5, 0], by
  intro zero
  have first := congrFun zero 0
  norm_num at first⟩

theorem waveNumber_five : waveNumber frequencyFive = 5 := by
  norm_num [waveNumber, waveSquare, frequencyFive]

theorem q5_rational_bound_all_curvatures (c : L2) :
    (118 / 125 : ℝ) * ‖c‖ ^ 2 ≤ curvatureEnergy 5 c :=
  curvature_coercive (by norm_num) c

theorem q5_improves_baseline :
    (1 + (5 : ℝ) ^ 2 / 8)⁻¹ = 8 / 33 ∧ (8 / 33 : ℝ) < lower := by
  norm_num [lower]

/-- This is the actual physical form, with nonzero constant curvature and no top constraint. -/
theorem q5_nonzero_physical_coercivity :
    (118 / 3125 : ℝ) ≤ ‖scalarAuxiliary point frequencyFive one‖ ^ 2 := by
  have bound := scalarCurvature_coercive point frequencyFive
    (by norm_num [point, parameters]) (by norm_num [point, parameters])
    (scalarAuxiliary point frequencyFive one)
  rw [scalarCurvature_auxiliary, one_norm_sq] at bound
  norm_num [physicalScale, point, parameters, waveNumber_five, lower] at bound ⊢
  exact bound

def onePhase : PhaseCurvature := WithLp.toLp 2 ![one, 0]

theorem onePhase_norm_sq : ‖onePhase‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖one‖ ^ 2 + ‖(0 : L2)‖ ^ 2 = 1
  rw [one_norm_sq, norm_zero]
  norm_num

theorem q5_both_phase_full_space_completion (g y : PhaseCurvature) :
    max 0 (2 * inner ℝ g y - (1 / 25 : ℝ) * phaseEnergy 5 y) ≤
      ‖phaseResidual point frequencyFive g‖ ^ 2 ∧
    ‖phaseResidual point frequencyFive g‖ ^ 2 ≤
      2 * inner ℝ g y - (1 / 25 : ℝ) * phaseEnergy 5 y +
        ‖g - (1 / 25 : ℝ) • phaseOperator 5 y‖ ^ 2 / (118 / 3125 : ℝ) := by
  have bound := phase_completion_bounds point frequencyFive
    (by norm_num [point, parameters]) (by norm_num [point, parameters]) g y
  norm_num [physicalScale, modeDepth, point, parameters, waveNumber_five, lower] at bound ⊢
  exact bound

theorem zero_density_is_zero_residual :
    phaseResidual point frequencyFive 0 = 0 := by
  ext v
  change inner ℝ (0 : PhaseCurvature) (phaseCurvature point frequencyFive v) = 0
  exact inner_zero_left _

/-- A deliberately poor auxiliary gives a negative center; clipping keeps a valid lower bound. -/
theorem poor_auxiliary_lower_clips :
    lowerWitness (phaseResidual point frequencyFive 0)
      (phaseAuxiliary point frequencyFive onePhase) < 0 ∧
    max 0 (lowerWitness (phaseResidual point frequencyFive 0)
      (phaseAuxiliary point frequencyFive onePhase)) = 0 := by
  have bound := phaseCurvature_coercive point frequencyFive
    (by norm_num [point, parameters]) (by norm_num [point, parameters])
    (phaseAuxiliary point frequencyFive onePhase)
  rw [phaseCurvature_auxiliary, onePhase_norm_sq] at bound
  have positive : 0 < ‖phaseAuxiliary point frequencyFive onePhase‖ ^ 2 := by
    norm_num [physicalScale, point, parameters, waveNumber_five, lower] at bound
    linarith
  rw [zero_density_is_zero_residual]
  change 2 * (0 : ℝ) - ‖phaseAuxiliary point frequencyFive onePhase‖ ^ 2 < 0 ∧
    max 0 (2 * (0 : ℝ) - ‖phaseAuxiliary point frequencyFive onePhase‖ ^ 2) = 0
  simp only [mul_zero, zero_sub]
  exact ⟨neg_neg_of_pos positive, max_eq_left (neg_nonpos.mpr positive.le)⟩

theorem zero_residual_zero_auxiliary :
    ‖phaseResidual point frequencyFive 0‖ ^ 2 = 0 ∧
    phaseEnergy 5 (0 : PhaseCurvature) = 0 ∧
    ‖(0 : PhaseCurvature) - (1 / 25 : ℝ) • phaseOperator 5 0‖ ^ 2 = 0 := by
  rw [zero_density_is_zero_residual]
  have operatorZero : phaseOperator 5 0 = 0 := by
    apply PiLp.ext
    intro i
    exact (curvatureOperator 5).map_zero
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), phaseEnergy,
    PiLp.zero_apply, curvatureEnergy, map_zero, smul_zero, add_zero,
    mul_zero, Finset.sum_const_zero, operatorZero, sub_zero, and_self]

end
end Navier.Semantics.FreeSurfaceResidualRegressions
