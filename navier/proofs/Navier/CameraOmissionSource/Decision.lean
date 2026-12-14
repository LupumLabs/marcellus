import Navier.CameraOmissionSource.Comparison
import Navier.FreeSurface.CameraSource
import Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords

/-! The emitted return uses the stored camera cap and the catalogue's omitted energy. -/

open Aeneas Aeneas.Std Result NavierCameraOmissionSource

namespace Navier.CameraOmissionSource.Decision

open Navier.FreeSurface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry entry_call)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords (rows)
open free_surface.response.camera_omission
open free_surface.response.catalogue_observation
open free_surface.response.probe.catalogue_observation (CatalogueObservation)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Meaning (observation : CatalogueObservation) (camera : CameraSource.Receipt)
    (tolerance : U64) (output : CameraMeanNzOmission) : Prop where
  observation_eq : output.observation = observation
  camera_eq : output.camera = camera
  tolerance_eq : output.tolerance_q32 = tolerance
  instant : camera_instant camera (rows observation.words 0 0).duration observation.words.time.bits =
    ok (.Ok output.elapsed_q32)
  comparison : compare_bound camera.density_cap.«raw» observation.components.omitted
    observation.components.energy_denominator tolerance =
      ok (.Ok (match output.decision with | .Certified => true | .Unresolved => false))

theorem successful (observation : CatalogueObservation) (camera : CameraSource.Receipt)
    (tolerance : U64) (output : CameraMeanNzOmission)
    (actual : decide_omission observation camera tolerance = ok (.Ok output)) :
    Meaning observation camera tolerance output := by
  have first := entry_call observation.words.rows 0#usize (by decide)
  have second := entry_call
    (entry observation.words.rows ⟨(0#usize : Usize).val, by decide⟩) 0#usize (by decide)
  simp only [decide_omission, CatalogueObservation.impl.words, bind_tc_ok, first, second,
    CellLocalTime.impl.bits] at actual
  obtain ⟨instantReply, calledInstant, actual⟩ := bind_success _ _ _ actual
  change camera_instant camera (rows observation.words 0 0).duration observation.words.time.bits =
    ok instantReply at calledInstant
  cases instantReply with
  | Err refusal =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok elapsed =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      CatalogueObservation.omitted_slope_energy, Components.omitted_energy, Components.energy,
      free_surface.camera.AdmittedAffineCamera.impl.density_cap,
      free_surface.camera.DensityCapQ32.raw_q32, CatalogueSlopeEnergy.impl.numerator,
      CatalogueSlopeEnergy.impl.denominator, reference.NonZeroRegister.register] at actual
    obtain ⟨compareReply, calledCompare, actual⟩ := bind_success _ _ _ actual
    cases compareReply with
    | Err capacity => simp at actual
    | Ok answer =>
      cases answer <;> simp only [Bool.false_eq_true, if_false, if_true] at actual <;>
        cases actual <;> exact ⟨rfl, rfl, rfl, calledInstant, calledCompare⟩

end Navier.CameraOmissionSource.Decision
