import Navier.Semantics.FreeSurfacePerspectiveRadialSweep
import Mathlib.MeasureTheory.Measure.Prod

/-! Physical sensor measures and uniform occupation of the actual radial sweep.
The unit parameter is an auxiliary interpolation variable, not shutter time.
Pushforward and product constructions preserve sensor mass without normalization. -/

namespace Navier.Semantics.FreeSurfacePerspectiveRadialOccupation

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectivePullback
  FreeSurfacePerspectiveRadialSweep
open scoped NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {η₀ η₁ : Horizontal → ℝ} {gradient₀ gradient₁ : Horizontal → Horizontal}
  {P : ℝ≥0} {lower upper D : ℝ}

/-- Unit Lebesgue measure in the auxiliary interpolation parameter. -/
def unitParameter : Measure ℝ := volume.restrict (Icc 0 1)

@[simp] theorem unitParameter_univ : unitParameter univ = 1 := by
  norm_num [unitParameter]

instance unitParameter_probability : IsProbabilityMeasure unitParameter := ⟨unitParameter_univ⟩

def jointSweep (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (z : ℝ × Horizontal) : Horizontal := sweep g₀ g₁ s z.1 z.2

theorem jointSweep_measurable (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D) :
    Measurable (jointSweep g₀ g₁ s) :=
  ((measurable_const.sub measurable_fst).smul ((hit_measurable g₀ s).comp measurable_snd)).add
    (measurable_fst.smul ((hit_measurable g₁ s).comp measurable_snd))

theorem sensor_region_subset_closedBall (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (s : SensorRegion P D) : s.region ⊆ Metric.closedBall s.aperture ((s.a0:ℝ)*D) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (div_le_iff₀ g₀.camera_pos).mp (s.look u hu)

theorem sensor_volume_finite (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (s : SensorRegion P D) : IsFiniteMeasure (volume.restrict s.region) := by
  apply isFiniteMeasure_restrict.mpr
  exact (lt_of_le_of_lt (measure_mono (sensor_region_subset_closedBall g₀ s))
    measure_closedBall_lt_top).ne

/-- Finite sensor density and the admitted look bound imply finite mass. -/
theorem sensor_measure_finite (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (s : SensorRegion P D) (ν : Measure Horizontal) (H : ℝ≥0)
    (density : ν ≤ H • volume.restrict s.region) : IsFiniteMeasure ν := by
  letI := sensor_volume_finite g₀ s
  exact isFiniteMeasure_of_le (H • volume.restrict s.region) density

theorem sweep_volume_map_le (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) :
    Measure.map (sweep g₀ g₁ s τ) (volume.restrict s.region) ≤
      ENNReal.ofReal (jPlus P upper D s.a0) •
        volume.restrict (sweep g₀ g₁ s τ '' s.region) := by
  apply Measure.le_iff.mpr
  intro A hA
  have result := lintegral_sweep_le g₀ g₁ s hτ (A.indicator (fun _ => 1))
  have transport := lintegral_map (μ := volume.restrict s.region)
    (f := A.indicator (fun _ => (1:ℝ≥0∞)))
    (measurable_const.indicator hA) (sweep_measurable g₀ g₁ s τ)
  rw [← transport] at result
  simpa only [lintegral_indicator_const hA, one_mul, Measure.smul_apply, smul_eq_mul] using result

theorem sweep_map_le (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) (ν : Measure Horizontal) (H : ℝ≥0)
    (density : ν ≤ H • volume.restrict s.region) :
    Measure.map (sweep g₀ g₁ s τ) ν ≤
      ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) •
        volume.restrict (sweep g₀ g₁ s τ '' s.region) := by
  calc
    _ ≤ Measure.map (sweep g₀ g₁ s τ) (H • volume.restrict s.region) :=
      Measure.map_mono density (sweep_measurable g₀ g₁ s τ)
    _ = H • Measure.map (sweep g₀ g₁ s τ) (volume.restrict s.region) := Measure.map_smul _ _ _
    _ ≤ H • (ENNReal.ofReal (jPlus P upper D s.a0) •
        volume.restrict (sweep g₀ g₁ s τ '' s.region)) := by
      gcongr
      exact sweep_volume_map_le g₀ g₁ s hτ
    _ = _ := by rw [← smul_assoc]; rfl

def parameterProduct (ν : Measure Horizontal) : Measure (ℝ × Horizontal) :=
  unitParameter.prod ν

instance parameterProduct_finite (ν : Measure Horizontal) [IsFiniteMeasure ν] :
    IsFiniteMeasure (parameterProduct ν) := by unfold parameterProduct; infer_instance

theorem parameterProduct_mass (ν : Measure Horizontal) [SFinite ν] :
    parameterProduct ν univ = ν univ := by
  rw [parameterProduct, ← univ_prod_univ, Measure.prod_prod, unitParameter_univ, one_mul]

theorem parameterProduct_real_mass (ν : Measure Horizontal) [SFinite ν] :
    (parameterProduct ν).real univ = ν.real univ := by
  simp only [measureReal_def, parameterProduct_mass]

theorem parameterProduct_mono (ν₀ ν : Measure Horizontal) [IsFiniteMeasure ν₀]
    (retained : ν ≤ ν₀) : parameterProduct ν ≤ parameterProduct ν₀ := by
  letI := isFiniteMeasure_of_le ν₀ retained
  apply Measure.le_iff.mpr
  intro A hA
  simp only [parameterProduct, Measure.prod_apply hA]
  exact lintegral_mono (fun τ => retained (Prod.mk τ ⁻¹' A))

theorem parameterProduct_omission (ν₀ ν : Measure Horizontal) [IsFiniteMeasure ν₀]
    (retained : ν ≤ ν₀) :
    parameterProduct (ν₀-ν)+parameterProduct ν = parameterProduct ν₀ := by
  letI := isFiniteMeasure_of_le ν₀ retained
  unfold parameterProduct
  rw [← Measure.prod_add, Measure.sub_add_cancel_of_le retained]

/-- This is the actual pushforward of the product, not a density certificate. -/
def occupation (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) : Measure Horizontal :=
  Measure.map (jointSweep g₀ g₁ s) (parameterProduct ν)

instance occupation_finite (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [IsFiniteMeasure ν] : IsFiniteMeasure (occupation g₀ g₁ s ν) := by
  unfold occupation
  infer_instance

theorem occupation_lintegral (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation g₀ g₁ s ν) =
      ∫⁻ τ in Icc (0:ℝ) 1, ∫⁻ u, q (sweep g₀ g₁ s τ u) ∂ν := by
  rw [occupation, lintegral_map hq (jointSweep_measurable g₀ g₁ s)]
  exact lintegral_prod _ (hq.comp (jointSweep_measurable g₀ g₁ s)).aemeasurable

theorem occupation_mass (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] : occupation g₀ g₁ s ν univ = ν univ := by
  rw [occupation, Measure.map_apply (jointSweep_measurable g₀ g₁ s) MeasurableSet.univ,
    preimage_univ, parameterProduct_mass]

theorem occupation_real_mass (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] :
    (occupation g₀ g₁ s ν).real univ = ν.real univ := by
  simp only [measureReal_def, occupation_mass]

theorem occupation_lintegral_le (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region)
    (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation g₀ g₁ s ν) ≤
      ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) * ∫⁻ X, q X := by
  letI := sensor_measure_finite g₀ s ν H density
  rw [occupation_lintegral g₀ g₁ s ν q hq]
  calc
    _ ≤ ∫⁻ τ in Icc (0:ℝ) 1,
        ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) * ∫⁻ X, q X := by
      apply setLIntegral_mono' measurableSet_Icc
      intro τ hτ
      rw [← lintegral_map hq (sweep_measurable g₀ g₁ s τ)]
      have bound := lintegral_mono' (f := q) (g := q)
        (sweep_map_le g₀ g₁ s hτ ν H density) (fun _ => le_rfl)
      rw [lintegral_smul_measure, smul_eq_mul] at bound
      have restricted : (∫⁻ X in sweep g₀ g₁ s τ '' s.region, q X) ≤ ∫⁻ X, q X :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      exact bound.trans (mul_le_mul_right restricted _)
    _ = _ := by
      change (∫⁻ _ : ℝ, _ ∂unitParameter) = _
      simp only [lintegral_const, unitParameter_univ, mul_one]

theorem occupation_le (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) (H : ℝ≥0) (density : ν ≤ H • volume.restrict s.region) :
    occupation g₀ g₁ s ν ≤
      ((H:ℝ≥0∞)*ENNReal.ofReal (jPlus P upper D s.a0)) • volume := by
  apply Measure.le_iff.mpr
  intro A hA
  have bound := occupation_lintegral_le g₀ g₁ s ν H density
    (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  simpa only [lintegral_indicator_const hA, one_mul, Measure.smul_apply, smul_eq_mul] using bound

/-- The original denominator is unchanged when only a submeasure is retained. -/
theorem occupation_original_mass_fraction (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν₀ ν : Measure Horizontal) [IsFiniteMeasure ν₀]
    (positive : 0 < ν₀.real univ) (retained : ν ≤ ν₀) :
    (occupation g₀ g₁ s ν).real univ / ν₀.real univ = ν.real univ / ν₀.real univ ∧
      (occupation g₀ g₁ s ν).real univ / ν₀.real univ ≤ 1 := by
  letI := isFiniteMeasure_of_le ν₀ retained
  rw [occupation_real_mass]
  refine ⟨rfl, (div_le_one positive).mpr ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top ν₀ univ) (retained univ)

end
end Navier.Semantics.FreeSurfacePerspectiveRadialOccupation
