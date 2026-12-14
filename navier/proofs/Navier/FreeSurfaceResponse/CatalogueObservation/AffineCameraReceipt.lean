import Navier.FreeSurfaceResponse.CatalogueObservation.AffineCamera
import Navier.Semantics.FreeSurfaceCameraAdmissionBridge

/-! The admitted camera's original weights give the common normalized spatial
measure for a fully covered catalogue comparison at one instant. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource

namespace Navier.FreeSurfaceResponse.CatalogueObservation

open MeasureTheory Navier.FreeSurface Navier.Semantics
open FreeSurfaceHorizontalRealization FreeSurfaceAffineCameraMeasure
open FreeSurfaceAffineCameraFinite FreeSurfaceCameraAdmissionBridge
open FreeSurfaceWeightedObservationMeasure
open scoped BigOperators ENNReal NNReal

set_option autoImplicit false
set_option warningAsError true

private theorem affineHitMixture_eq_normalized_map {n : ℕ}
    (A : Fin n → Matrix2) (b : Fin n → Horizontal) (weights : Fin n → ℝ≥0)
    (positive : 0 < ∑ j, (weights j : ℝ)) :
    affineHitMixture A b weights = ENNReal.ofReal (((sourceMeasure weights).real Set.univ)⁻¹) •
      Measure.map (FreeSurfaceAffineCameraFinite.hit A b) (sourceMeasure weights) := by
  have total_pos : 0 < ∑ j, weights j := by exact_mod_cast positive
  have mapped : Measure.map (FreeSurfaceAffineCameraFinite.hit A b) (sourceMeasure weights) =
      Measure.sum (fun j => (weights j : ℝ≥0∞) • hitMeasure (A j) (b j)) := by
    rw [sourceMeasure, Measure.map_sum (hit_measurable A b).aemeasurable]
    congr 1
    funext j
    rw [Measure.map_smul, branchSource, Measure.dirac_prod,
      Measure.map_map (hit_measurable A b) measurable_prodMk_left, hitMeasure]
    rfl
  rw [sourceMeasure_real_univ, mapped, affineHitMixture, Measure.sum_fintype, Measure.sum_fintype,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, ENNReal.ofReal_inv_of_pos positive, ← NNReal.coe_sum,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_div total_pos.ne', div_eq_mul_inv,
    mul_comm (weights j : ℝ≥0∞)]

private theorem sourceMeasure_time_eq {n : ℕ} (weights : Fin n → ℝ≥0) (times : Fin n → ℝ)
    (instant : ℝ) (same : ∀ j, weights j ≠ 0 → times j = instant) :
    ∀ᵐ z ∂sourceMeasure weights, FreeSurfaceAffineCameraFinite.time times z = instant := by
  rw [sourceMeasure]
  apply Measure.ae_sum_iff.mpr
  intro j
  by_cases zero : weights j = 0
  · simp [zero]
  · apply Measure.ae_smul_measure
    rw [branchSource, Measure.dirac_prod]
    exact (ae_map_iff measurable_prodMk_left.aemeasurable
      ((time_measurable times) (measurableSet_singleton instant))).mpr
      (Filter.Eventually.of_forall (fun _ => same j zero))

/-- Zero omitted camera mass gives full coverage. The shared branch tag gives
one observation instant, and the normalized spatial image is the affine mixture. -/
theorem full_instant_observation_of_meaning (origin : ℝ) (window : CameraSource.Window)
    (branches : Slice CameraSource.Branch) (receipt : CameraSource.Receipt)
    (meaning : CameraSource.Meaning branches window receipt)
    (choices : Choices branches) (selected : Selected branches choices)
    (covered : receipt.omitted_mass.val = 0) (instant : ℝ)
    (same : ∀ j, originalWeights branches j ≠ 0 → times origin branches j = instant) :
    let o := observationOfMeaning origin branches window receipt meaning choices selected
    o.retained = o.original ∧
      (∀ᵐ z ∂o.original, o.time z = instant) ∧
      affineHitMixture (matrices choices) (offsets choices) (originalWeights branches) =
        ENNReal.ofReal (o.mass⁻¹) • Measure.map o.hit o.retained := by
  let o := observationOfMeaning origin branches window receipt meaning choices selected
  have facts := meaning_realizes origin branches window receipt meaning choices selected
  obtain ⟨original, _, time_eq, hit_eq, _, _⟩ := facts.observation
  have omitted : o.omitted.real Set.univ = 0 := by
    rw [o.omitted_mass]
    change (cameraOfMeaning origin branches window receipt meaning choices selected).mass -
      (coverageOfMeaning origin branches window receipt meaning choices selected).retained.real
        Set.univ = 0
    simpa only [covered, Nat.cast_zero] using facts.omitted_mass
  have omitted_zero : o.omitted = 0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp omitted)
  have full := o.measure_split
  rw [omitted_zero, zero_add] at full
  refine ⟨full, ?_, ?_⟩
  · change ∀ᵐ z ∂o.original, o.time z = instant
    rw [original, time_eq]
    exact sourceMeasure_time_eq _ _ _ same
  · have normalizer : o.mass = (sourceMeasure (originalWeights branches)).real Set.univ := by
      rw [Observation.mass, original]
    rw [full, normalizer, original, hit_eq]
    exact affineHitMixture_eq_normalized_map _ _ _
      (admissible_of_meaning origin branches window receipt meaning choices selected).positive

/-- A successful public admission supplies the density bound for every
positive-weight selected affine branch. -/
theorem admit_affine_camera_mixture_catalogue_omitted_slope (origin : ℝ)
    (window : CameraSource.Window) (branches : Slice CameraSource.Branch)
    (receipt : CameraSource.Receipt)
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt))
    (choices : Choices branches) (selected : Selected branches choices)
    (k0 : ℝ) (mask : Mask) (a : Coefficients) :
    |∫ x, normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x) -
        normalZ (directionSlope k0 (retain mask a) ![1,0] x)
          (directionSlope k0 (retain mask a) ![0,1] x)
        ∂affineHitMixture (matrices choices) (offsets choices) (originalWeights branches)| ≤
      Real.sqrt ((densityBound receipt : ℝ) * energy k0 (omitted mask a)) := by
  obtain ⟨meaning, _⟩ := CameraSource.admit_public_success window branches receipt actual
  have admitted := admissible_of_meaning origin branches window receipt meaning choices selected
  exact affine_camera_mixture_catalogue_omitted_slope _ _ _ _ k0 mask a
    admitted.positive admitted.determinant admitted.image_inside admitted.inverse_bound

end Navier.FreeSurfaceResponse.CatalogueObservation
