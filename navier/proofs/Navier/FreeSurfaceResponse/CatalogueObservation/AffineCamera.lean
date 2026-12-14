import Navier.FreeSurfaceResponse.CatalogueObservation.Spectral
import Navier.Semantics.FreeSurfaceAffineCameraMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! Transfer of the finite catalogue's omitted slope energy to a common,
fully covered affine camera footprint at a single instant. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

open MeasureTheory
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Navier.Semantics.FreeSurfacePhysicalFourier
open Navier.Semantics.FreeSurfaceAffineCameraMeasure
open scoped BigOperators ENNReal NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- A camera probability measure dominated by `D` times the reference measure
transfers a reference mean-square slope bound `S` to a vertical normal mean
error bound of `sqrt (D * S)`. Both normals are averaged on the same measure. -/
theorem camera_mean_normal_difference
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure ν]
    {D : ℝ≥0} {S : ℝ} {x y u v : Ω → ℝ}
    (dom : ν ≤ (D : ℝ≥0∞) • μ)
    (fullMeas : AEStronglyMeasurable (fun z => normalZ (x z) (y z)) ν)
    (keptMeas : AEStronglyMeasurable (fun z => normalZ (u z) (v z)) ν)
    (slopeInt : Integrable (fun z => (x z - u z) ^ 2 + (y z - v z) ^ 2) μ)
    (slopeBound : (∫ z, (x z - u z) ^ 2 + (y z - v z) ^ 2 ∂μ) ≤ S) :
    |∫ z, normalZ (x z) (y z) - normalZ (u z) (v z) ∂ν| ≤
      Real.sqrt ((D : ℝ) * S) := by
  let f : Ω → ℝ := fun z => normalZ (x z) (y z) - normalZ (u z) (v z)
  let r : Ω → ℝ := fun z => (x z - u z) ^ 2 + (y z - v z) ^ 2
  change |∫ z, f z ∂ν| ≤ Real.sqrt ((D : ℝ) * S)
  have fullL2 : MemLp (fun z => normalZ (x z) (y z)) 2 ν :=
    MemLp.of_bound fullMeas 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (normalZ_range (x z) (y z)).1.le]
      exact (normalZ_range (x z) (y z)).2)
  have keptL2 : MemLp (fun z => normalZ (u z) (v z)) 2 ν :=
    MemLp.of_bound keptMeas 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (normalZ_range (u z) (v z)).1.le]
      exact (normalZ_range (u z) (v z)).2)
  have fL2 : MemLp f 2 ν := fullL2.sub keptL2
  have rScaled : Integrable r ((D : ℝ≥0∞) • μ) := slopeInt.smul_measure ENNReal.coe_ne_top
  have cameraSlope : (∫ z, r z ∂ν) ≤ (D : ℝ) * ∫ z, r z ∂μ := by
    calc
      _ ≤ ∫ z, r z ∂((D : ℝ≥0∞) • μ) :=
        integral_mono_measure dom (Filter.Eventually.of_forall fun z => by dsimp [r]; positivity)
          rScaled
      _ = _ := by rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have cameraNormal : (∫ z, f z ^ 2 ∂ν) ≤ (D : ℝ) * S := calc
    _ ≤ ∫ z, r z ∂ν :=
      integral_mono ((memLp_two_iff_integrable_sq fL2.1).mp fL2) (rScaled.mono_measure dom)
        (fun z => normalZ_difference_square (x z) (y z) (u z) (v z))
    _ ≤ (D : ℝ) * ∫ z, r z ∂μ := cameraSlope
    _ ≤ _ := mul_le_mul_of_nonneg_left slopeBound D.coe_nonneg
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun _ : Ω => zero_le_one))
    (Filter.Eventually.of_forall (fun z => norm_nonneg (f z)))
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp _ 2 ν))
    (by simpa only [ENNReal.ofReal_ofNat] using fL2.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, probReal_univ,
    smul_eq_mul, ← Real.sqrt_eq_rpow, Real.sqrt_one, Real.norm_eq_abs, sq_abs] at holder
  exact ((abs_integral_le_integral_abs (f := f) (μ := ν)).trans holder).trans
    (Real.sqrt_le_sqrt cameraNormal)

/-- The reference mean-square is the energy of the actual omitted modes of `a`.
The same camera probability measure averages both catalogue fields. -/
theorem camera_catalogue_omitted_slope (D : ℝ≥0) (k0 : ℝ) (mask : Mask) (a : Coefficients)
    {ν : Measure Horizontal} [IsProbabilityMeasure ν] (dom : ν ≤ (D : ℝ≥0∞) • area) :
    |∫ x, normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x) -
        normalZ (directionSlope k0 (retain mask a) ![1,0] x)
          (directionSlope k0 (retain mask a) ![0,1] x) ∂ν| ≤
      Real.sqrt ((D : ℝ) * energy k0 (omitted mask a)) := by
  have hx := direction_continuous k0 a ![1,0]
  have hy := direction_continuous k0 a ![0,1]
  have hu := direction_continuous k0 (retain mask a) ![1,0]
  have hv := direction_continuous k0 (retain mask a) ![0,1]
  have continuousSlopeDifference : Continuous (fun x =>
      (directionSlope k0 a ![1,0] x - directionSlope k0 (retain mask a) ![1,0] x) ^ 2 +
      (directionSlope k0 a ![0,1] x - directionSlope k0 (retain mask a) ![0,1] x) ^ 2) :=
    ((hx.sub hu).pow 2).add ((hy.sub hv).pow 2)
  apply camera_mean_normal_difference dom
    (continuous_normalZ_comp hx hy).aestronglyMeasurable
    (continuous_normalZ_comp hu hv).aestronglyMeasurable
    (continuous_integrable continuousSlopeDifference)
  rw [area_patchMean continuousSlopeDifference, omittedted_mean_square]

/-- An affine image entirely in the unit patch supplies the common, fully
covered footprint. The inverse absolute determinant bounds its density. -/
theorem affine_camera_catalogue_omitted_slope
    (A : Matrix2) (b : Horizontal) (D : ℝ≥0) (k0 : ℝ) (mask : Mask) (a : Coefficients)
    (nonzero : Matrix.det A ≠ 0)
    (inside : Set.MapsTo (affine A b) unitPatch unitPatch)
    (density : |Matrix.det A|⁻¹ ≤ (D : ℝ)) :
    |∫ x, normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x) -
        normalZ (directionSlope k0 (retain mask a) ![1,0] x)
          (directionSlope k0 (retain mask a) ![0,1] x) ∂hitMeasure A b| ≤
      Real.sqrt ((D : ℝ) * energy k0 (omitted mask a)) :=
  camera_catalogue_omitted_slope D k0 mask a (hitMeasure_le A b D nonzero inside density)

/-- Combine the full affine footprints using the original branch weight fractions. -/
def affineHitMixture {n : ℕ} (A : Fin n → Matrix2) (b : Fin n → Horizontal)
    (weights : Fin n → ℝ≥0) : Measure Horizontal :=
  Measure.sum (fun j => (↑(weights j / ∑ i, weights i) : ℝ≥0∞) • hitMeasure (A j) (b j))

private theorem affineHitMixture_apply {n : ℕ} (A : Fin n → Matrix2) (b : Fin n → Horizontal)
    (weights : Fin n → ℝ≥0) {s : Set Horizontal} (hs : MeasurableSet s) :
    affineHitMixture A b weights s =
      ∑ j, (↑(weights j / ∑ i, weights i) : ℝ≥0∞) * hitMeasure (A j) (b j) s := by
  rw [affineHitMixture, Measure.sum_apply _ hs, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul]

private theorem weightFractions_sum {n : ℕ} (weights : Fin n → ℝ≥0)
    (positive : 0 < ∑ j, (weights j : ℝ)) :
    (∑ j, (↑(weights j / ∑ i, weights i) : ℝ≥0∞)) = 1 := by
  have total_pos : 0 < ∑ j, weights j := by exact_mod_cast positive
  rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, div_self total_pos.ne', ENNReal.coe_one]

theorem affineHitMixture_probability {n : ℕ} (A : Fin n → Matrix2) (b : Fin n → Horizontal)
    (weights : Fin n → ℝ≥0) (positive : 0 < ∑ j, (weights j : ℝ)) :
    IsProbabilityMeasure (affineHitMixture A b weights) where
  measure_univ := by
    rw [affineHitMixture_apply A b weights MeasurableSet.univ]
    simpa only [measure_univ, mul_one] using weightFractions_sum weights positive

theorem affineHitMixture_le {n : ℕ} (A : Fin n → Matrix2) (b : Fin n → Horizontal)
    (weights : Fin n → ℝ≥0) (D : ℝ≥0) (positive : 0 < ∑ j, (weights j : ℝ))
    (nonzero : ∀ j, weights j ≠ 0 → Matrix.det (A j) ≠ 0)
    (inside : ∀ j, weights j ≠ 0 → Set.MapsTo (affine (A j) (b j)) unitPatch unitPatch)
    (density : ∀ j, weights j ≠ 0 → |Matrix.det (A j)|⁻¹ ≤ (D : ℝ)) :
    affineHitMixture A b weights ≤ (D : ℝ≥0∞) • area := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [affineHitMixture_apply A b weights hs, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ j, (↑(weights j / ∑ i, weights i) : ℝ≥0∞) * ((D : ℝ≥0∞) * area s) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases zero : weights j = 0
      · simp [zero]
      · have bound := hitMeasure_le (A j) (b j) D (nonzero j zero) (inside j zero) (density j zero)
        have onSet := bound s
        rw [Measure.smul_apply, smul_eq_mul] at onSet
        exact mul_le_mul_right onSet _
    _ = _ := by rw [← Finset.sum_mul, weightFractions_sum weights positive, one_mul]

/-- All positive-weight branches use the same instant and the same full and
retained fields. The error bound is independent of the number of branches. -/
theorem affine_camera_mixture_catalogue_omitted_slope {n : ℕ}
    (A : Fin n → Matrix2) (b : Fin n → Horizontal) (weights : Fin n → ℝ≥0)
    (D : ℝ≥0) (k0 : ℝ) (mask : Mask) (a : Coefficients)
    (positive : 0 < ∑ j, (weights j : ℝ))
    (nonzero : ∀ j, weights j ≠ 0 → Matrix.det (A j) ≠ 0)
    (inside : ∀ j, weights j ≠ 0 → Set.MapsTo (affine (A j) (b j)) unitPatch unitPatch)
    (density : ∀ j, weights j ≠ 0 → |Matrix.det (A j)|⁻¹ ≤ (D : ℝ)) :
    |∫ x, normalZ (directionSlope k0 a ![1,0] x) (directionSlope k0 a ![0,1] x) -
        normalZ (directionSlope k0 (retain mask a) ![1,0] x)
          (directionSlope k0 (retain mask a) ![0,1] x) ∂affineHitMixture A b weights| ≤
      Real.sqrt ((D : ℝ) * energy k0 (omitted mask a)) := by
  letI := affineHitMixture_probability A b weights positive
  exact camera_catalogue_omitted_slope D k0 mask a
    (affineHitMixture_le A b weights D positive nonzero inside density)

end
end Navier.FreeSurfaceResponse.CatalogueObservation
