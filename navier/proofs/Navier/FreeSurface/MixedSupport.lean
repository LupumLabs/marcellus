import Navier.Semantics.FreeSurfaceCameraAdmissionBridge
import Navier.Semantics.FreeSurfaceMixedSupportObservation

/-! Retained-weight camera interpretation rooted in the actual public admission.
The source window is unchanged; an explicit enclosing horizon is used by the
continuous solution consumer. Extra unresolved mass uses the same branch time
and hit maps, with its own enclosing-horizon premise; it adds no branch times. -/

namespace Navier.FreeSurface.MixedSupport

open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource
open Set Filter MeasureTheory Navier.Semantics
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceCamera
open FreeSurfaceWeightedObservationMeasure FreeSurfaceAffineCameraMeasure FreeSurfaceAffineCameraFinite
open FreeSurfaceCameraAdmissionBridge FreeSurfaceMixedSupportObservation
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

noncomputable section

variable {window : CameraSource.Window} {branches : Slice CameraSource.Branch}
  {receipt : CameraSource.Receipt}

def meaning (actual : free_surface.camera.admit window branches = ok (.Ok receipt)) :
    CameraSource.Meaning branches window receipt :=
  (CameraSource.admit_public_success window branches receipt actual).1

theorem public_view (actual : free_surface.camera.admit window branches = ok (.Ok receipt)) :
    CameraSource.PublicView branches window receipt :=
  (CameraSource.admit_public_success window branches receipt actual).2

theorem retained_nonzero_original
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
    (j : Fin branches.length) (positive : retainedWeights branches j ≠ 0) :
    originalWeights branches j ≠ 0 := by
  intro zero
  apply positive
  exact le_antisymm ((retainedWeights_le branches window receipt (meaning actual) j).trans_eq zero)
    (show (0 : ℝ≥0) ≤ retainedWeights branches j from bot_le)

variable (origin : ℝ)
  (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
  (choices : Choices branches) (selected : Selected branches choices)
  (a b : ℝ)
  (containsWindow : Icc (first origin window) (last origin window) ⊆ Icc a b)

/-- Reuse source geometry only where retained weight is positive. Joint
domination is reconstructed relative to the retained weights' own marginal. -/
def retainedAdmissible (positive : 0 < receipt.retained_mass.val) :
    Admissible (matrices choices) (offsets choices) (times origin branches)
      (retainedWeights branches) (densityBound receipt) a b := by
  have original := admissible_of_meaning origin branches window receipt (meaning actual) choices selected
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [retainedWeights_sum, ← (meaning actual).retained_mass]
    exact_mod_cast positive
  · intro j nonzero
    exact containsWindow (original.time_inside j (retained_nonzero_original actual j nonzero))
  · intro j nonzero
    exact original.determinant j (retained_nonzero_original actual j nonzero)
  · intro j nonzero
    exact original.image_inside j (retained_nonzero_original actual j nonzero)
  · intro j nonzero
    exact original.inverse_bound j (retained_nonzero_original actual j nonzero)

def retainedCamera (positive : 0 < receipt.retained_mass.val) : Camera (Source branches.length) a b :=
  camera (matrices choices) (offsets choices) (times origin branches) (retainedWeights branches)
    (densityBound receipt) a b (retainedAdmissible origin actual choices selected a b containsWindow positive)

theorem retained_camera_mass (positive : 0 < receipt.retained_mass.val) :
    (retainedCamera origin actual choices selected a b containsWindow positive).mass =
      (receipt.retained_mass.val : ℝ) := by
  rw [retainedCamera, camera_mass, retainedWeights_sum, ← (meaning actual).retained_mass]

theorem retained_camera_marginal (positive : 0 < receipt.retained_mass.val) :
    (retainedCamera origin actual choices selected a b containsWindow positive).timeMarginal =
      Measure.sum (fun j => (retainedWeights branches j : ℝ≥0∞) •
        Measure.dirac (times origin branches j)) :=
  camera_timeMarginal _ _ _ _ _ _ _ _

theorem retained_camera_joint (positive : 0 < receipt.retained_mass.val) :
    (retainedCamera origin actual choices selected a b containsWindow positive).joint ≤
      (retainedCamera origin actual choices selected a b containsWindow positive).product :=
  (retainedCamera origin actual choices selected a b containsWindow positive).density

variable (extra : Measure (Source branches.length)) [IsFiniteMeasure extra]
  (extra_inside : ∀ᵐ z ∂extra,
    FreeSurfaceAffineCameraFinite.time (times origin branches) z ∈ Icc a b)

/-- The source's original and retained weights keep their distinct roles.
Extra unresolved acquisition is added only to the full original measure. -/
def observation : Observation (Source branches.length) a b where
  original := sourceMeasure (originalWeights branches) + extra
  finite := inferInstance
  positive := by
    rw [measureReal_add_apply, sourceMeasure_real_univ, originalWeights_sum,
      ← (meaning actual).original_mass]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast (meaning actual).positive_mass) ENNReal.toReal_nonneg
  retained := sourceMeasure (retainedWeights branches)
  le_original := by
    intro s
    exact (sourceMeasure_mono (retainedWeights_le branches window receipt (meaning actual)) s).trans
      (le_add_right le_rfl)
  time := FreeSurfaceAffineCameraFinite.time (times origin branches)
  hit := FreeSurfaceAffineCameraFinite.hit (matrices choices) (offsets choices)
  time_measurable := time_measurable _
  hit_measurable := hit_measurable _ _
  time_inside := by
    rw [ae_add_measure_iff]
    refine ⟨?_, extra_inside⟩
    exact (cameraOfMeaning origin branches window receipt (meaning actual) choices selected).time_inside.mono
      (fun _ inside => containsWindow inside)

theorem original_mass :
    (observation origin actual choices selected a b containsWindow extra extra_inside).mass =
      (receipt.original_mass.val : ℝ) + extra.real univ := by
  change (sourceMeasure (originalWeights branches) + extra).real univ = _
  rw [measureReal_add_apply, sourceMeasure_real_univ, originalWeights_sum,
    ← (meaning actual).original_mass]

theorem retained_mass :
    (observation origin actual choices selected a b containsWindow extra extra_inside).retained.real univ =
      (receipt.retained_mass.val : ℝ) := by
  change (sourceMeasure (retainedWeights branches)).real univ = _
  rw [sourceMeasure_real_univ, retainedWeights_sum, ← (meaning actual).retained_mass]

theorem omitted_mass :
    (observation origin actual choices selected a b containsWindow extra extra_inside).omitted.real univ =
      (receipt.omitted_mass.val : ℝ) + extra.real univ := by
  rw [Observation.omitted_mass, original_mass, retained_mass]
  have conserved : (receipt.omitted_mass.val : ℝ) + receipt.retained_mass.val = receipt.original_mass.val := by
    exact_mod_cast (meaning actual).omitted_mass
  linarith

def diffuse (positive : 0 < receipt.retained_mass.val) :
    RetainedCamera (observation origin actual choices selected a b containsWindow extra extra_inside) where
  camera := retainedCamera origin actual choices selected a b containsWindow positive
  original_eq := rfl
  time_eq := rfl
  hit_eq := rfl

theorem zero_retained (zero : receipt.retained_mass.val = 0) :
    (observation origin actual choices selected a b containsWindow extra extra_inside).retained = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  apply (measureReal_eq_zero_iff).mp
  rw [retained_mass, zero]
  norm_num

/-- Actual public getter equations and the interpreted original denominator
are exported together; no caller-provided Meaning is accepted. -/
theorem public_getter_masses :
    free_surface.camera.AdmittedAffineCamera.impl.original_mass receipt = ok receipt.original_mass ∧
      free_surface.camera.AdmittedAffineCamera.impl.retained_mass receipt = ok receipt.retained_mass ∧
      free_surface.camera.AdmittedAffineCamera.impl.omitted_mass receipt = ok receipt.omitted_mass ∧
      (observation origin actual choices selected a b containsWindow extra extra_inside).mass =
        (receipt.original_mass.val : ℝ) + extra.real univ := by
  have view := public_view actual
  exact ⟨view.original, view.retained, view.omitted,
    original_mass origin actual choices selected a b containsWindow extra extra_inside⟩

end
end Navier.FreeSurface.MixedSupport
