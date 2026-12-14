import Navier.Semantics.FreeSurfaceModalCandidateResidual

/-! Exact candidate and residual agreement under the accepted unit-mode isometry. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateUnit

open Set FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateResidual FreeSurfaceSourceDual
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem candidateRate_unit (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (unit : waveNumber k = 1) :
    formStateUnit (actualPhysicalPoint r parameters) k unit (candidateRate r parameters k) =
      FreeSurfaceSourceReconstruction.sourceRate r parameters := by
  rw [candidateRate, formStateUnit_encodeForm, chartLift_unit]
  rfl

theorem normalLoad_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (n : PhaseVector) :
    unitLoadPullback p k unit (FreeSurfaceSourceReconstruction.normalForceDual p n) =
      FreeSurfaceModeTraction.normalLoad (FreeSurfaceHilbert.toPositivePoint p) k n := by
  ext v
  rw [unitLoadPullback_apply, FreeSurfaceModeTraction.normalLoad_apply]
  change inner ℝ n (FreeSurfaceHilbert.normalTrace p
    (FreeSurfaceHilbert.inclusion p (formUnit p k unit v))) = _
  rw [← inclusion_unit, normalTrace_unit]
  rfl

theorem formPivot_unit (p : FreeSurfaceHilbert.AdmittedPoint) (k : Frequency) (unit : waveNumber k = 1) (w : W (FreeSurfaceHilbert.toPositivePoint p) k) :
    unitFormDualPullback p k unit (FreeSurfaceTimeRegularization.formPivot p (formStateUnit p k unit w)) =
      FreeSurfaceModeWeakEnergy.formPivot (FreeSurfaceHilbert.toPositivePoint p) k w := by
  change unitFormDualPullback p k unit (FreeSurfaceStateSpace.pivot p
    (FreeSurfaceStateSpace.stateInclusion p (formStateUnit p k unit w))) = _
  rw [← stateInclusion_unit, pivot_unit]
  rfl

theorem residual_unit (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (unit : waveNumber k = 1) (start t : ℝ) :
    residual r parameters k start t =
      unitLoadPullback _ k unit (FreeSurfaceSourceDual.residualDual r parameters start t) := by
  let p := actualPhysicalPoint r parameters
  have primary := FreeSurfaceSourceReconstruction.reconstruction_balance r parameters start t
  have mapped := congrArg (unitFormDualPullback p k unit) primary
  rw [← candidateRate_unit r parameters k unit, ← candidateForm_unit r parameters k unit start t] at mapped
  dsimp only [p] at mapped
  simp only [map_add, formPivot_unit, coupledForm_unit, map_sub, momentumInsert_unit] at mapped
  have normal : unitLoadPullback p k unit (FreeSurfaceSourceReconstruction.announcedForceDual r parameters start t) =
      FreeSurfaceModeTraction.normalLoad (FreeSurfaceHilbert.toPositivePoint p) k (FreeSurfaceSourceCell.forcing r start t) :=
    normalLoad_unit p k unit _
  rw [normal] at mapped
  have inserted : FreeSurfaceStateSpace.physicalKinematicInsert p
      (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t) =
      stateUnit p k unit (physicalKinematicInsert (FreeSurfaceHilbert.toPositivePoint p) k (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)) :=
    (physicalKinematicInsert_unit p k unit _).symm
  rw [inserted, pivot_unit] at mapped
  have generic := reconstruction_balance r parameters k start t
  ext v
  have first := congrArg (fun ell => ell (energyForm (FreeSurfaceHilbert.toPositivePoint p) k v 0)) mapped
  have second := congrArg (fun ell => ell (energyForm (FreeSurfaceHilbert.toPositivePoint p) k v 0)) generic
  dsimp only [p] at first second
  simp only [add_apply, momentumInsert_apply, sub_apply, formVelocity_energyForm] at first second
  linarith

theorem residual_unit_norm (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (unit : waveNumber k = 1) (start t : ℝ) :
    ‖residual r parameters k start t‖ = ‖FreeSurfaceSourceDual.residualDual r parameters start t‖ := by
  rw [residual_unit r parameters k unit start t, unitLoadPullback_norm]

end
end Navier.Semantics.FreeSurfaceModalCandidateUnit
