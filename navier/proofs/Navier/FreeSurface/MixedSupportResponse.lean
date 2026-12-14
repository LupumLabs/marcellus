import Navier.FreeSurface.MixedSupport

/-! Actual admission and public receipt contacts compose with the existing
continuous weak-solution response bound. Physical response meaning is explicit. -/

namespace Navier.FreeSurface.MixedSupport

open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource
open Set Filter MeasureTheory Navier.Semantics FreeSurfaceModeFamily FreeSurfaceGlobalStateSpace
open FreeSurfaceGlobalEvolution FreeSurfaceCamera FreeSurfaceWeightedObservationMeasure
open FreeSurfaceVisibilityCoverage FreeSurfaceAffineCameraFinite FreeSurfaceCameraAdmissionBridge
open FreeSurfaceMixedSupportObservation
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

noncomputable section

variable {window : CameraSource.Window} {branches : Slice CameraSource.Branch}
  {receipt : CameraSource.Receipt}
  (origin : ℝ) (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
  (choices : Choices branches) (selected : Selected branches choices)
  (a b : ℝ) (containsWindow : Icc (first origin window) (last origin window) ⊆ Icc a b)
  (extra : Measure (Source branches.length)) [IsFiniteMeasure extra]
  (extra_inside : ∀ᵐ z ∂extra, FreeSurfaceAffineCameraFinite.time (times origin branches) z ∈ Icc a b)

/-- The source's actual original getter word remains in the denominator even
when its own coverage is partial and additional unresolved mass is present. -/
theorem public_response {p : Point} (ordered : a < b)
    {f g : FreeSurfaceGlobalTraction.Input p a b} {x y : State p}
    (u : Solution f x) (v : Solution g y) (positive : 0 < receipt.retained_mass.val)
    {firstResponse secondResponse : Source branches.length → ℝ}
    (firstIntegrable : Integrable firstResponse
      (observation origin actual choices selected a b containsWindow extra extra_inside).original)
    (secondIntegrable : Integrable secondResponse
      (observation origin actual choices selected a b containsWindow extra extra_inside).original)
    {gain oscillation : ℝ} (gainNonnegative : 0 ≤ gain) (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂(observation origin actual choices selected a b containsWindow extra extra_inside).original,
      |secondResponse z - firstResponse z| ≤ oscillation)
    (response : ∀ᵐ z ∂(observation origin actual choices selected a b containsWindow extra extra_inside).retained,
      |secondResponse z - firstResponse z| ≤ gain * ‖RetainedCamera.slopeError
        (diffuse origin actual choices selected a b containsWindow extra extra_inside positive) ordered u v z‖) :
    CameraSource.PublicView branches window receipt ∧
      |output (observation origin actual choices selected a b containsWindow extra extra_inside) secondResponse -
        output (observation origin actual choices selected a b containsWindow extra extra_inside) firstResponse| ≤
      (gain * ((receipt.retained_mass.val : ℝ) * Real.sqrt (RetainedCamera.energyAverage
        (diffuse origin actual choices selected a b containsWindow extra extra_inside positive) u v)) +
        oscillation * ((receipt.omitted_mass.val : ℝ) + extra.real univ)) /
          ((receipt.original_mass.val : ℝ) + extra.real univ) := by
  refine ⟨public_view actual, ?_⟩
  have bound := RetainedCamera.response_bound
    (diffuse origin actual choices selected a b containsWindow extra extra_inside positive)
    ordered u v firstIntegrable secondIntegrable gainNonnegative oscillationNonnegative range response
  rw [original_mass, omitted_mass] at bound
  change _ ≤ (gain * ((retainedCamera origin actual choices selected a b containsWindow positive).mass * _) + _) / _ at bound
  rw [retained_camera_mass] at bound
  exact bound

/-- Zero retained source mass constructs no diffuse camera and needs only the
original response range. The source's omitted mass and extra mass are charged. -/
theorem public_zero_response (zero : receipt.retained_mass.val = 0)
    {firstResponse secondResponse : Source branches.length → ℝ}
    (firstIntegrable : Integrable firstResponse
      (observation origin actual choices selected a b containsWindow extra extra_inside).original)
    (secondIntegrable : Integrable secondResponse
      (observation origin actual choices selected a b containsWindow extra extra_inside).original)
    {oscillation : ℝ} (oscillationNonnegative : 0 ≤ oscillation)
    (range : ∀ᵐ z ∂(observation origin actual choices selected a b containsWindow extra extra_inside).original,
      |secondResponse z - firstResponse z| ≤ oscillation) :
    CameraSource.PublicView branches window receipt ∧
      |output (observation origin actual choices selected a b containsWindow extra extra_inside) secondResponse -
        output (observation origin actual choices selected a b containsWindow extra extra_inside) firstResponse| ≤
      (0 + oscillation * ((receipt.omitted_mass.val : ℝ) + extra.real univ)) /
        ((receipt.original_mass.val : ℝ) + extra.real univ) := by
  refine ⟨public_view actual, ?_⟩
  have bound := zero_retention_bound
    (observation origin actual choices selected a b containsWindow extra extra_inside)
    (zero_retained origin actual choices selected a b containsWindow extra extra_inside zero)
    firstIntegrable secondIntegrable oscillationNonnegative range
  rwa [original_mass, omitted_mass] at bound

end
end Navier.FreeSurface.MixedSupport
