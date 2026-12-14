import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Wake

/-! Exact unit-energy weights in the retained and generated phase sums. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep

open Continuation GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.Semantics FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

variable {first next : Trajectory}

def retainedUnitInstallEnergy (next : Trajectory) (m : Fin 3) : ℚ :=
  Modal.scalarEnergy (sourceCell next) ((sourceCell next).frequency m) Modal.unitInitial

def generatedUnitInstallEnergy (next : Trajectory) (k : GeneratedWave first) : ℚ :=
  Modal.scalarEnergy (sourceCell next) (generatedFrequency k) Modal.unitInitial

def retainedUnitEndpointEnergy (wake : JoinedStep first next) (m : Fin 3) : ℚ :=
  Modal.scalarEnergy (sourceCell next) ((sourceCell next).frequency m) (wake.retained.unitSteps m).endpoint

def generatedUnitEndpointEnergy (wake : JoinedStep first next) (k : GeneratedWave first) : ℚ :=
  Modal.scalarEnergy (sourceCell next) (generatedFrequency k) (wake.generatedSteps k).endpoint

/-- Squared normalized input phases weight the exact unit energy at install. -/
theorem retainedInstallEnergy_eq_sum (first next : Trajectory) :
    retainedInstallEnergy first next = ∑ m : Fin 3,
      ‖retainedInitialHeightPhases first m‖ ^ 2 * (retainedUnitInstallEnergy next m : ℝ) := by
  change (∑ m : Fin 3, Modal.energy (sourceCell next) ((sourceCell next).frequency m)
    ((Modal.bandInitial (retainedRational first) (retainedInverseRootTwo first)).coefficients m)) = _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Modal.bandInitial_coefficients, Modal.energy_scalePhases]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, retainedInitialHeightPhases_apply,
    retainedUnitInstallEnergy, Finset.sum_mul, retainedRational, retainedInverseRootTwo]

theorem generatedInstallEnergy_eq_sum (first next : Trajectory) :
    generatedInstallEnergy first next = ∑ k : GeneratedWave first,
      ‖generatedInitialHeightPhases k‖ ^ 2 * (generatedUnitInstallEnergy next k : ℝ) := by
  unfold generatedInstallEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [generatedInitial, Modal.energy_scalePhases]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, generatedInitialHeightPhases_apply,
    generatedUnitInstallEnergy, Finset.sum_mul, generatedRational, generatedInverseRootTwo]

/-- Physical energy of the actual forced-minus-forced endpoint equals the
sum assembled from the signed input phases and the modal unit energies. -/
theorem retainedEndpointEnergy_eq_sum (wake : JoinedStep first next) :
    wake.retainedEndpointEnergy = ∑ m : Fin 3,
      ‖retainedInitialHeightPhases first m‖ ^ 2 * (wake.retainedUnitEndpointEnergy m : ℝ) := by
  change (∑ m : Fin 3, Modal.energy (sourceCell next) ((sourceCell next).frequency m)
    ((wake.retained.difference (lastStage (sourceCell next).method)).coefficients m)) = _
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wake.retained.difference_mode_energy _ m (RetainedWake.lastStage_active _), Modal.energy_scalePhases]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, retainedInitialHeightPhases_apply,
    retainedUnitEndpointEnergy, Modal.UnitStep.endpoint, Finset.sum_mul, retainedRational, retainedInverseRootTwo]

theorem generatedEndpointEnergy_eq_sum (wake : JoinedStep first next) :
    wake.generatedEndpointEnergy = ∑ k : GeneratedWave first,
      ‖generatedInitialHeightPhases k‖ ^ 2 * (wake.generatedUnitEndpointEnergy k : ℝ) := by
  unfold generatedEndpointEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [generatedStage, Modal.energy_scalePhases]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, generatedInitialHeightPhases_apply,
    generatedUnitEndpointEnergy, Modal.UnitStep.endpoint, Finset.sum_mul, generatedRational, generatedInverseRootTwo]

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.JoinedStep
