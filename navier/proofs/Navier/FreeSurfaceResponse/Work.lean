import Navier.FreeSurfaceResponse.Modal
import Navier.FreeSurfaceResponse.Temporal

/-! Arbitrary-candidate accounts use the existing coupled form.
The residual is defined on the full original modal test space; vanishing
retained Galerkin rows is not asserted to annihilate this functional. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def fullResidual (p : Point) (k : Frequency) (rate : X p k) (candidate : W p k)
    (load : StrongDual ℝ (V p k)) : StrongDual ℝ (W p k) :=
  pivot p k rate + coupledForm p k candidate - load.comp (formVelocity p k)

theorem fullResidual_self (p : Point) (k : Frequency) (rate : X p k)
    (candidate : W p k) (load : StrongDual ℝ (V p k)) :
    fullResidual p k rate candidate load candidate =
      inner ℝ rate (stateInclusion p k candidate) + ‖formVelocity p k candidate‖^2 -
        load (formVelocity p k candidate) := by
  simp only [fullResidual, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, pivot_apply, coupledForm_self]

def momentumResidual (p : Point) (k : Frequency) (velocityRate velocity : V p k)
    (height : PhaseVector) (load : StrongDual ℝ (V p k)) (test : V p k) : ℝ :=
  inner ℝ (inclusion p k velocityRate) (inclusion p k test) + inner ℝ velocity test +
    restoringWeight p k * inner ℝ height (normalVelocityTrace p k test) - load test

def kinematicResidual (p : Point) (k : Frequency) (velocity : V p k)
    (heightRate : PhaseVector) : PhaseVector := heightRate - normalVelocityTrace p k velocity

theorem residual_split (p : Point) (k : Frequency) (velocityRate velocity test : V p k)
    (heightRate height testHeight : PhaseVector) (load : StrongDual ℝ (V p k)) :
    fullResidual p k (encodeState p k (inclusion p k velocityRate) heightRate)
        (encodeForm p k velocity height) load (encodeForm p k test testHeight) =
      momentumResidual p k velocityRate velocity height load test +
        restoringWeight p k * inner ℝ (kinematicResidual p k velocity heightRate) testHeight := by
  simp only [fullResidual, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, pivot_apply, stateInclusion_encodeForm,
    encodeState_inner, coupledForm_apply, encodeForm_velocity, encodeForm_heightEnergy,
    energyNormalTrace_apply, normalVelocityTrace_inclusion, momentumResidual,
    kinematicResidual, inner_sub_left, real_inner_smul_left, inner_smul_right]
  linear_combination
    (inner ℝ height (normalTrace p k (inclusion p k test)) -
      inner ℝ (normalTrace p k (inclusion p k velocity)) testHeight) * heightScale_sq p k

theorem euler_account (p : Point) (k : Frequency) (dt : ℝ) (nonzero : dt ≠ 0)
    (old : X p k) (candidate : W p k) (load : StrongDual ℝ (V p k)) :
    Temporal.energy (stateInclusion p k candidate) - Temporal.energy old +
      ‖stateInclusion p k candidate-old‖^2/2 + dt*‖formVelocity p k candidate‖^2 =
      dt*load (formVelocity p k candidate) +
        dt*fullResidual p k (dt⁻¹ • (stateInclusion p k candidate-old)) candidate load candidate := by
  have flip : inner ℝ (stateInclusion p k candidate-old) (stateInclusion p k candidate) =
      inner ℝ (stateInclusion p k candidate) (stateInclusion p k candidate-old) := real_inner_comm _ _
  rw [fullResidual_self, real_inner_smul_left, flip, Temporal.euler_pairing]
  field_simp
  ring

theorem radau_account (p : Point) (k : Frequency) (dt : ℝ) (nonzero : dt ≠ 0)
    (old : X p k) (candidate : Fin 2 → W p k) (load : Fin 2 → StrongDual ℝ (V p k)) :
    Temporal.energy (stateInclusion p k (candidate 1)) - Temporal.energy old +
      Temporal.radauLoss old (fun stage => stateInclusion p k (candidate stage)) +
        dt*Temporal.weighted (fun stage => ‖formVelocity p k (candidate stage)‖^2) =
      dt*Temporal.weighted (fun stage => load stage (formVelocity p k (candidate stage))) +
        dt*Temporal.weighted (fun stage =>
          fullResidual p k ((2*dt)⁻¹ • Temporal.numerator old
            (fun index => stateInclusion p k (candidate index)) stage)
              (candidate stage) (load stage) (candidate stage)) := by
  simp_rw [fullResidual_self, real_inner_smul_left]
  have time := Temporal.radau_pairing old (fun stage => stateInclusion p k (candidate stage))
  simp only [Temporal.weighted] at time ⊢
  have flip (stage : Fin 2) :
      inner ℝ (Temporal.numerator old (fun index => stateInclusion p k (candidate index)) stage)
        (stateInclusion p k (candidate stage)) =
      inner ℝ (stateInclusion p k (candidate stage))
        (Temporal.numerator old (fun index => stateInclusion p k (candidate index)) stage) := real_inner_comm _ _
  rw [flip 0, flip 1]
  rw [← time]
  field_simp
  ring

end
end Navier.FreeSurfaceResponse
