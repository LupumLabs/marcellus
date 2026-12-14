import Navier.CameraOmissionSource.Decision
import Navier.CameraOmissionSource.Instant
import Navier.FreeSurfaceResponse.CatalogueObservation.AffineCameraReceipt
import Navier.FreeSurfaceResponseSurfaceObservationSource.Producer

/-! A certified decision bounds the scalar vertical-normal change on the
common normalized camera footprint of the same committed catalogue instant. -/

open Aeneas Aeneas.Std Result NavierCameraOmissionSource

namespace Navier.CameraOmissionSource

open MeasureTheory Navier.FreeSurface Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.CatalogueObservation
open Navier.FreeSurfaceResponseSurfaceObservationSource
open Navier.Semantics.FreeSurfaceCameraAdmissionBridge
open free_surface.response.camera_omission
open free_surface.response.probe.catalogue_observation (CatalogueObservation)
open scoped ENNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The source calls identify the omitted slope energy, density cap, and
one-sided catalogue evaluation used in the comparison. The camera's origin
is the start of this cell, so time in the acquisition is local elapsed time. -/
theorem decision_on_admitted_camera
    (observation : CatalogueObservation)
    (window : CameraSource.Window) (branches : Slice CameraSource.Branch)
    (camera : CameraSource.Receipt)
    (admitted : NavierFreeSurfaceCameraSource.free_surface.camera.admit window branches =
      ok (.Ok camera))
    (choices : Choices branches) (selected : Selected branches choices)
    (packet : observation.words =
      CapturedWords.packet observation.cell.receipt observation.words.time observation.words.mask)
    (evaluated :
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.evaluate
        observation.words = ok (.Ok observation.components))
    (tolerance : U64) (output : CameraMeanNzOmission)
    (actual : decide_omission observation camera tolerance = ok (.Ok output)) :
    let k0 := Returned.fundamental observation.words
    let a := Returned.coefficients observation.words
    let mask := CapturedWords.selected observation.words.mask
    let relativeTime := wordValue observation.cell.receipt.duration.bits.val *
      wordValue observation.words.time.bits.val
    let limit : ℝ := (tolerance.val : ℝ) / 2 ^ 32
    let acquisition := observationOfMeaning 0 branches window camera
      (CameraSource.admit_success window branches camera admitted) choices selected
    let footprint := ENNReal.ofReal (acquisition.mass⁻¹) •
      Measure.map acquisition.hit acquisition.retained
    acquisition.retained = acquisition.original ∧
      (∀ᵐ z ∂acquisition.original, acquisition.time z = relativeTime) ∧
      (output.decision = .Certified ↔
        (densityBound camera : ℝ) * energy k0 (omitted mask a) ≤ limit ^ 2) ∧
      (output.decision = .Certified →
        |∫ x, normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x) -
          normalZ (directionSlope k0 (retain mask a) ![1,0] x)
            (directionSlope k0 (retain mask a) ![0,1] x) ∂footprint| ≤ limit) := by
  dsimp only
  let receipt := observation.cell.receipt
  let time := observation.words.time
  let mask := observation.words.mask
  let relativeTime := wordValue receipt.duration.bits.val * wordValue time.bits.val
  have generated := Decision.successful observation camera tolerance output actual
  have catalogueCall :
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.evaluate
        (CapturedWords.packet receipt time mask) = ok (.Ok observation.components) := by
    rw [← packet]
    exact evaluated
  have energies := (Producer.original_words_successful receipt time mask observation.components
    catalogueCall).energies
  rw [← packet] at energies
  have sameDuration : (CapturedWords.rows observation.words 0 0).duration = receipt.duration.bits := by
    rw [packet, CapturedWords.row_captured]
    rfl
  have instantCall := generated.instant
  rw [sameDuration] at instantCall
  obtain ⟨covered, elapsed, branchTimes⟩ :=
    Instant.camera_instant_successful camera receipt.duration.bits time.bits output.elapsed_q32 instantCall
  have cameraMeaning := CameraSource.admit_success window branches camera admitted
  have q32 : (CameraModel.scale : ℝ) = (2 : ℝ) ^ 32 := by norm_num [CameraModel.scale]
  have common : ∀ j, originalWeights branches j ≠ 0 → times 0 branches j = relativeTime := by
    intro j positive
    have within : j.val < camera.count.val := by
      rw [cameraMeaning.length_eq]
      exact j.isLt
    have stored := cameraMeaning.stored j.val j.isLt
    have nonzero : (camera.branches.val[j.val]!).original_weight.val ≠ 0 := by
      rw [stored]
      intro zero
      apply positive
      simp only [originalWeights, branch, zero, Nat.cast_zero]
    have branchTime := branchTimes j.val within nonzero
    rw [stored] at branchTime
    simpa only [times, branch, zero_add, branchTime, q32, relativeTime] using elapsed
  obtain ⟨full, sameTime, footprint⟩ := full_instant_observation_of_meaning 0 window branches
    camera cameraMeaning choices selected covered relativeTime common
  have comparison := Comparison.real_bound _ _ _ tolerance _ energies.positive generated.comparison
  change _ ↔ ((camera.density_cap.«raw».val : ℝ) / 2 ^ 32) *
    Returned.quotient observation.components.omitted observation.components.energy_denominator ≤ _
    at comparison
  rw [energies.omitted] at comparison
  have density : (densityBound camera : ℝ) = (camera.density_cap.«raw».val : ℝ) / 2 ^ 32 := by
    change (camera.density_cap.«raw».val : ℝ) / (CameraModel.scale : ℝ) = _
    rw [q32]
  rw [← density] at comparison
  have disposition : output.decision = .Certified ↔
      (densityBound camera : ℝ) * energy (Returned.fundamental observation.words)
        (omitted (CapturedWords.selected observation.words.mask)
          (Returned.coefficients observation.words)) ≤ ((tolerance.val : ℝ) / 2 ^ 32) ^ 2 := by
    cases decision : output.decision <;> simpa [decision] using comparison
  refine ⟨full, sameTime, disposition, ?_⟩
  intro certified
  rw [← footprint]
  apply (admit_affine_camera_mixture_catalogue_omitted_slope 0 window branches camera admitted
    choices selected _ _ _).trans
  exact (Real.sqrt_le_left (by positivity)).mpr (disposition.mp certified)

end
end Navier.CameraOmissionSource
