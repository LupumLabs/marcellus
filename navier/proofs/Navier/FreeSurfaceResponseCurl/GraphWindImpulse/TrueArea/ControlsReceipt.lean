import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.ControlsWords

/-! The stationary control tests the same scalar allowance and real row
integral as the committed-cell comparison. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.FreeSurfaceResponseDetail (Sector)
open GraphWindImpulse.Controls (unitParameters)
open Projection (BasisIndex)
open Continuation
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private theorem parameters_eq (method : Method) : (stationaryTrajectory method).parameters = p :=
  congrArg ResidualPolynomial.RationalParameters.parameters (stationary_parameters method)

theorem stationary_graph (method : Method) (θ : ℝ) :
    (stationaryTrajectory method).graph θ = stationaryGraph (1 / 8) := by
  unfold Trajectory.graph stationaryGraph
  rw [parameters_eq]
  apply congrArg (physicalHeight p)
  funext m
  apply PiLp.ext
  intro ph
  change Trajectory.powerValue θ ((stationaryTrajectory method).heightCoefficient m ph) = _
  simp [Trajectory.powerValue, stationary_heightCoefficient, realPhase, Fin.sum_univ_three,
    show (2 : Fin 3) ≠ 0 by decide]

theorem stationary_applied (method : Method) (θ : ℝ) :
    (stationaryTrajectory method).applied θ = stationaryApplied (1 / 8) := by
  funext x a
  unfold Trajectory.applied stationaryApplied
  rw [parameters_eq]
  apply congrArg (fun f => physicalHeight p f x)
  funext m
  apply PiLp.ext
  intro ph
  change Trajectory.powerValue θ ((stationaryTrajectory method).loadCoefficient m a ph) =
    (Fin.lastCases _ _ a : PhaseVector) ph
  simp only [Trajectory.powerValue, stationary_loadCoefficient, Fin.sum_univ_two, Fin.val_zero,
    pow_zero, mul_one, Fin.val_one, pow_one, one_ne_zero, if_true, if_false, Rat.cast_zero, zero_mul, add_zero]
  refine Fin.lastCases ?_ (fun j => ?_) a
  · rfl
  · simp only [Trajectory.cartesianPhase, Fin.lastCases_castSucc]
    rfl

private theorem powerCoefficient_zero (method : Method) (k : BasisIndex) (j : Fin 3) :
    (stationaryTrajectory method).powerCoefficient k j = 0 := by
  simp [Trajectory.powerCoefficient, stationary_velocityCoefficient]

theorem stationary_velocity (method : Method) (θ : ℝ) :
    (stationaryTrajectory method).velocity θ = 0 := by
  funext z x a
  simp [(stationaryTrajectory method).velocity_sum, Trajectory.powerValue, powerCoefficient_zero]

theorem stationary_windError_zero (method : Method) : windError (stationaryTrajectory method) = 0 := by
  let c := stationaryTrajectory method
  have profile (j : Fin 3) (s : Sector) : Projection.activeProfile c.order (sourceRate c j) s = 0 := by
    funext m ph
    simp [Projection.activeProfile, sourceRate, c, stationary_velocityCoefficient]
  have modal (j m a : Fin 3) (ph : Fin 2) : sourceModal c j m a ph = 0 := by
    unfold sourceModal Projection.velocityPolynomials Stretching.scaledVelocityEntry
    rw [profile, profile]
    refine Fin.lastCases ?_ (fun j => ?_) a
    · rfl
    · rw [Fin.lastCases_castSucc]
      fin_cases ph <;> simp [Stretching.quarterTurn]
  change windError c = 0
  simp [windError, powerCap, velocityCap, modal]

theorem stationary_windWork_zero (method : Method) (model : GraphMechanical.SurfaceModel) :
    windWork (stationaryTrajectory method) model true = 0 := by
  have mean (θ : ℝ) : windMean (stationaryTrajectory method) model true θ = 0 := by
    unfold windMean
    have density (x : Horizontal) : windDensity (stationaryTrajectory method) model true θ x = 0 := by
      simp [windDensity, loadPower, stationary_velocity]
    rw [funext density]
    exact GraphMechanical.normalizedMean_const _ 0
  simp [windWork, mean]

theorem stationary_clearance (method : Method) :
    let c := stationaryTrajectory method
    2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2 := by
  have cap : heightCap (stationaryTrajectory method) = 1 / 8 := by
    unfold heightCap heightPhaseCap phaseCap
    norm_num [stationary_heightCoefficient, stationaryState, Fin.sum_univ_three, Fin.sum_univ_two,
      show (2 : Fin 3) ≠ 0 by decide]
  dsimp only
  rw [cap, stationary_parameters]
  norm_num [unitParameters]

theorem stationary_rowError_eq (method : Method) :
    rowError (stationaryTrajectory method) stationaryIndex = stationaryRowError method (1 / 8) := by
  rw [rowError_eq_integral, stationaryRowError, stationary_duration, parameters_eq]
  simp only [stationary_graph, stationary_applied, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, one_mul]

/-- The original scalar allowance and both whole-cell works vanish on this
admitted stationary datum. Its active poloidal row has a nonzero area error. -/
theorem stationary_scalar_counterexample (method : Method) :
    let c := stationaryTrajectory method
    c.active stationaryIndex ∧
    (2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2) ∧
    windError c = 0 ∧ trueWindWork c = 0 ∧ proxyWindWork c = 0 ∧
    physicalRowError c stationaryIndex < 0 := by
  refine ⟨by change (0 : ℕ) < 2; decide, stationary_clearance method, stationary_windError_zero method,
    stationary_windWork_zero method .exact, stationary_windWork_zero method .polynomial, ?_⟩
  rw [← rowError_physicalSeconds, stationary_rowError_eq]
  exact stationary_rowError_neg method

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls
