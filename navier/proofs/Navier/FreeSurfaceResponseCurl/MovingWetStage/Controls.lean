import Navier.FreeSurfaceResponseCurl.MovingWetStage.Residual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Failure cases for frozen mass and for incomplete root checks. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open ReciprocalGraph (EnergyState inverseTableau)
open Real
open scoped Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Scalar shear with the mass primitive of the no-slip polynomial 1+z. -/
def shearMass (h : ℝ) : ℝ →L[ℝ] ℝ :=
  (((1 + h) ^ 3 / 3 : ℝ)) • ContinuousLinearMap.id ℝ ℝ

theorem shearMass_wet_column (h v : ℝ) :
    shearMass h v = ∫ z in (-1 : ℝ)..h, v * (1 + z) ^ 2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (f := fun z : ℝ => z ^ 2) 1, integral_pow]
  simp [shearMass]
  ring

private def shearSystem : System ℝ ℝ where
  duration := 1
  source := 0
  wind := 0
  stiffness := ContinuousLinearMap.id ℝ ℝ
  mass := shearMass
  strain := fun _ => 0
  trace := fun _ => 0
  convection := fun _ => 0

private def shearPair (h : ℝ) (j : Fin 2) : EnergyState ℝ ℝ :=
  if j = 0 then WithLp.toLp 2 (1, h) else 0

/-- Perturb the first-stage graph height while holding both velocities and
the prior state fixed. The frozen mass direction is zero, while the true
momentum derivative is 3/2. -/
theorem dropping_mass_shape_wrong :
    HasDerivAt (fun h => (shearSystem.rawRow (shearPair h) 0).1) (3 / 2) 0 ∧
      ¬ HasDerivAt (fun h => (shearSystem.rawRow (shearPair h) 0).1) 0 0 := by
  have formula (h : ℝ) : (shearSystem.rawRow (shearPair h) 0).1 =
      ((1 + h) ^ 3 / 3) * (3 / 2) := by
    simp [shearSystem, System.rawRow, shearPair, shearMass, inverseTableau]
  have good : HasDerivAt (fun h => (shearSystem.rawRow (shearPair h) 0).1) (3 / 2) 0 := by
    simp_rw [formula]
    have d := ((((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow 3).div_const 3).mul_const (3 / 2)
    norm_num at d
    exact d
  refine ⟨good, ?_⟩
  intro bad
  have different := good.unique bad
  norm_num at different

/-- The center Newton map for this residual has zero derivative and
zero defect at zero. Both zero and one solve the equation in radius one. -/
theorem center_only_does_not_imply_unique :
    let F := fun x : ℝ => x * (1 - x)
    F 0 = 0 ∧ HasDerivAt (fun x => x - F x) 0 0 ∧
      (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 ∧ F 1 = 0 ∧ (1 : ℝ) ≠ 0 := by
  intro F
  refine ⟨by simp [F], ?_, by norm_num [Metric.mem_closedBall, Real.dist_eq], by simp [F], by norm_num⟩
  have square : (fun x => x - F x) = fun x => x ^ 2 := by
    funext x
    dsimp [F]
    ring
  rw [square]
  simpa using (hasDerivAt_id' (0 : ℝ)).fun_pow 2

/-- An arbitrarily small positive candidate residual can occur in an
equation without a real zero. -/
theorem candidate_defect_does_not_imply_exists (epsilon : ℝ) (positive : 0 < epsilon) :
    ∃ F : ℝ → ℝ, 0 < ‖F 0‖ ∧ ‖F 0‖ < epsilon ∧ ∀ x, F x ≠ 0 := by
  have half : 0 < epsilon / 2 := by positivity
  refine ⟨fun x => x ^ 2 + epsilon / 2, ?_, ?_, ?_⟩
  · change 0 < ‖(0 : ℝ) ^ 2 + epsilon / 2‖
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.norm_eq_abs, abs_of_pos half]
    exact half
  · change ‖(0 : ℝ) ^ 2 + epsilon / 2‖ < epsilon
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.norm_eq_abs, abs_of_pos half]
    linarith
  · intro x
    exact (add_pos_of_nonneg_of_pos (sq_nonneg x) half).ne'

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
