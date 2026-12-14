import Navier.Semantics.FreeSurfaceCameraMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Diffuse affine branches in turns, with the existing normalized physical area. -/

namespace Navier.Semantics.FreeSurfaceAffineCameraMeasure

open Set Filter MeasureTheory FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def unitPatch : Set Horizontal := Icc 0 (fun _ => 1)
def unitMeasure : Measure Horizontal := volume.restrict unitPatch

instance : IsProbabilityMeasure unitMeasure where
  measure_univ := by
    simp [unitMeasure, unitPatch, Real.volume_Icc_pi]

theorem unitMeasure_ae_patch : ∀ᵐ y ∂unitMeasure, y ∈ unitPatch :=
  ae_restrict_mem measurableSet_Icc

def affine (A : Matrix2) (b : Horizontal) (y : Horizontal) : Horizontal :=
  Matrix.toLin' A y + b

def physicalScale (y : Horizontal) : Horizontal := period • y

def hit (A : Matrix2) (b : Horizontal) (y : Horizontal) : Horizontal :=
  physicalScale (affine A b y)

def hitMeasure (A : Matrix2) (b : Horizontal) : Measure Horizontal :=
  Measure.map (hit A b) unitMeasure

theorem affine_continuous (A : Matrix2) (b : Horizontal) : Continuous (affine A b) :=
  (Matrix.toLin' A).continuous_of_finiteDimensional.add continuous_const

theorem physicalScale_continuous : Continuous physicalScale :=
  continuous_id.const_smul period

theorem hit_continuous (A : Matrix2) (b : Horizontal) : Continuous (hit A b) :=
  physicalScale_continuous.comp (affine_continuous A b)

instance hitMeasure_probability (A : Matrix2) (b : Horizontal) :
    IsProbabilityMeasure (hitMeasure A b) where
  measure_univ := by
    rw [hitMeasure, Measure.map_apply (hit_continuous A b).measurable MeasurableSet.univ]
    simp

theorem area_normalization :
    area = ((ENNReal.ofReal period)⁻¹ ^ 2) • volume.restrict patch := by
  apply Measure.pi_eq
  intro s hs
  have axis (i : Fin 2) :
      axisMeasure (s i) = (ENNReal.ofReal period)⁻¹ * volume (s i ∩ Icc 0 period) := by
    rw [axisMeasure, Measure.smul_apply, restrict_Ioc_eq_restrict_Icc,
      Measure.restrict_apply (hs i)]
    rfl
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have inter : (univ.pi s) ∩ patch =
      univ.pi (fun i : Fin 2 => s i ∩ Icc 0 period) := by
    ext y
    constructor
    · rintro ⟨hy, hlo, hhi⟩ i _
      exact ⟨hy i (mem_univ i), hlo i, hhi i⟩
    · intro hy
      exact ⟨fun i _ => (hy i (mem_univ i)).1,
        fun i => (hy i (mem_univ i)).2.1, fun i => (hy i (mem_univ i)).2.2⟩
  rw [inter, volume_pi_pi]
  simp only [Fin.prod_univ_two, axis, smul_eq_mul]
  ring

theorem physicalScale_preimage_patch : physicalScale ⁻¹' patch = unitPatch := by
  ext y
  constructor
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := hy.1 i
      change 0 ≤ period * y i at h
      exact nonneg_of_mul_nonneg_right h period_pos
    · have h := hy.2 i
      change period * y i ≤ period at h
      nlinarith [period_pos]
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change 0 ≤ period * y i
      exact mul_nonneg period_pos.le (hy.1 i)
    · change period * y i ≤ period
      nlinarith [period_pos, hy.2 i]

theorem physicalScale_map_volume :
    Measure.map physicalScale volume = ((ENNReal.ofReal period)⁻¹ ^ 2) • volume := by
  have hdet : Matrix.det (Matrix.diagonal (fun _ : Fin 2 => period)) ≠ 0 := by
    simpa only [Matrix.det_diagonal, Fin.prod_univ_two] using
      mul_ne_zero (ne_of_gt period_pos) (ne_of_gt period_pos)
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hfun : (Matrix.toLin' (Matrix.diagonal (fun _ : Fin 2 => period)) :
      Horizontal → Horizontal) = physicalScale := by
    ext y i
    simp [physicalScale, Matrix.diagonal_toLin']
  have coefficient : ENNReal.ofReal |(Matrix.diagonal (fun _ : Fin 2 => period)).det⁻¹| =
      (ENNReal.ofReal period)⁻¹ ^ 2 := by
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, abs_inv, abs_mul,
      abs_of_pos period_pos, mul_inv, pow_two]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr period_pos.le),
      ENNReal.ofReal_inv_of_pos period_pos]
  simpa only [hfun, coefficient] using hmap

theorem physicalScale_map_unitMeasure : Measure.map physicalScale unitMeasure = area := by
  rw [unitMeasure, ← physicalScale_preimage_patch,
    ← Measure.restrict_map physicalScale_continuous.measurable
      (show MeasurableSet patch from measurableSet_Icc),
    physicalScale_map_volume, Measure.restrict_smul, area_normalization]

theorem affine_map_volume (A : Matrix2) (b : Horizontal) (hdet : Matrix.det A ≠ 0) :
    Measure.map (affine A b) volume = ENNReal.ofReal (|Matrix.det A|⁻¹) • volume := by
  have htranslation : Measure.map (fun y : Horizontal => y + b) volume = volume :=
    Measure.IsAddRightInvariant.map_add_right_eq_self b
  have measurableTranslation : Measurable (fun y : Horizontal => y + b) :=
    (continuous_id.add continuous_const).measurable
  change Measure.map ((fun y : Horizontal => y + b) ∘ Matrix.toLin' A) volume = _
  rw [← Measure.map_map measurableTranslation
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul, htranslation]
  simp only [abs_inv]

theorem affine_map_unitMeasure_le (A : Matrix2) (b : Horizontal)
    (hdet : Matrix.det A ≠ 0) (inside : MapsTo (affine A b) unitPatch unitPatch) :
    Measure.map (affine A b) unitMeasure ≤
      ENNReal.ofReal (|Matrix.det A|⁻¹) • unitMeasure := by
  have support : ∀ᵐ y ∂Measure.map (affine A b) unitMeasure, y ∈ unitPatch := by
    apply (ae_map_iff (affine_continuous A b).measurable.aemeasurable
      measurableSet_Icc).mpr
    exact unitMeasure_ae_patch.mono inside
  calc
    Measure.map (affine A b) unitMeasure =
        (Measure.map (affine A b) unitMeasure).restrict unitPatch :=
      (Measure.restrict_eq_self_of_ae_mem support).symm
    _ ≤ (Measure.map (affine A b) volume).restrict unitPatch :=
      Measure.restrict_mono_measure
        (Measure.map_mono Measure.restrict_le_self (affine_continuous A b).measurable) _
    _ = ENNReal.ofReal (|Matrix.det A|⁻¹) • unitMeasure := by
      rw [affine_map_volume A b hdet, Measure.restrict_smul]
      rfl

theorem hitMeasure_le_inverse (A : Matrix2) (b : Horizontal)
    (hdet : Matrix.det A ≠ 0) (inside : MapsTo (affine A b) unitPatch unitPatch) :
    hitMeasure A b ≤ ENNReal.ofReal (|Matrix.det A|⁻¹) • area := by
  have h := Measure.map_mono (affine_map_unitMeasure_le A b hdet inside)
    physicalScale_continuous.measurable
  change Measure.map (physicalScale ∘ affine A b) unitMeasure ≤ _
  simpa only [Measure.map_map physicalScale_continuous.measurable
    (affine_continuous A b).measurable, Measure.map_smul, physicalScale_map_unitMeasure] using h

theorem hitMeasure_le (A : Matrix2) (b : Horizontal) (B : ℝ≥0)
    (hdet : Matrix.det A ≠ 0) (inside : MapsTo (affine A b) unitPatch unitPatch)
    (inverse_le : |Matrix.det A|⁻¹ ≤ (B : ℝ)) :
    hitMeasure A b ≤ (B : ℝ≥0∞) • area := by
  apply (hitMeasure_le_inverse A b hdet inside).trans
  apply Measure.le_iff.mpr
  intro s _
  simpa only [Measure.smul_apply, smul_eq_mul] using
    mul_le_mul_left (ENNReal.ofReal_le_coe.mpr inverse_le) (area s)

theorem hitMeasure_le_of_det_floor (A : Matrix2) (b : Horizontal) (δ : ℝ)
    (positive : 0 < δ) (floor : δ ≤ |Matrix.det A|)
    (inside : MapsTo (affine A b) unitPatch unitPatch) :
    hitMeasure A b ≤ ENNReal.ofReal (δ⁻¹) • area := by
  have hdet : Matrix.det A ≠ 0 := abs_pos.mp (lt_of_lt_of_le positive floor)
  apply (hitMeasure_le_inverse A b hdet inside).trans
  apply Measure.le_iff.mpr
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using one_div_le_one_div_of_le positive floor

theorem hitMeasure_ae_patch (A : Matrix2) (b : Horizontal)
    (inside : MapsTo (affine A b) unitPatch unitPatch) :
    ∀ᵐ x ∂hitMeasure A b, x ∈ patch := by
  apply (ae_map_iff (hit_continuous A b).measurable.aemeasurable measurableSet_Icc).mpr
  filter_upwards [unitMeasure_ae_patch] with y hy
  have h := inside hy
  rw [← physicalScale_preimage_patch] at h
  exact h

end
end Navier.Semantics.FreeSurfaceAffineCameraMeasure
