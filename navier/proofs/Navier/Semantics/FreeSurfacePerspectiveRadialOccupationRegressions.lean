import Navier.Semantics.FreeSurfacePerspectiveRadialOccupation

/-! Mass and actual-pushforward regressions for the auxiliary radial occupation.
The atomic controls are admissible sensor labels but have no finite area density. -/

namespace Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions

open Set MeasureTheory TractionCapBoundary FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectiveRadialSweep
  FreeSurfacePerspectiveRadialOccupation
open scoped NNReal ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {η η₀ η₁ : Horizontal → ℝ} {gradient gradient₀ gradient₁ : Horizontal → Horizontal}
  {P : ℝ≥0} {lower upper D : ℝ}

theorem zero_retention (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν₀ : Measure Horizontal) :
    parameterProduct (0 : Measure Horizontal) = 0 ∧
      occupation g₀ g₁ s 0 = 0 ∧
      (occupation g₀ g₁ s 0).real univ / ν₀.real univ = 0 := by
  simp [parameterProduct, occupation]

/-- Scaling the physical measure scales the entire product and pushforward. -/
theorem physical_mass_scaling (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] (c : ℝ≥0) :
    parameterProduct (c • ν) = c • parameterProduct ν ∧
      occupation g₀ g₁ s (c • ν) = c • occupation g₀ g₁ s ν := by
  have product : parameterProduct (c • ν) = c • parameterProduct ν := by
    change unitParameter.prod ((c : ℝ≥0∞) • ν) =
      (c : ℝ≥0∞) • unitParameter.prod ν
    exact Measure.prod_smul_right _
  refine ⟨product, ?_⟩
  rw [occupation, product, Measure.map_smul]
  rfl

theorem physical_real_mass_scaling (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν : Measure Horizontal) [SFinite ν] (c : ℝ≥0) :
    (parameterProduct (c • ν)).real univ = (c : ℝ) * ν.real univ ∧
      (occupation g₀ g₁ s (c • ν)).real univ = (c : ℝ) * ν.real univ := by
  constructor
  · rw [(physical_mass_scaling g₀ g₁ s ν c).1, measureReal_nnreal_smul_apply,
      parameterProduct_real_mass]
  · rw [(physical_mass_scaling g₀ g₁ s ν c).2, measureReal_nnreal_smul_apply,
      occupation_real_mass]

private theorem half_retained (ν₀ : Measure Horizontal) : (1 / 2 : ℝ≥0) • ν₀ ≤ ν₀ := by
  apply Measure.le_iff.mpr
  intro A _
  simp only [Measure.smul_apply]
  calc
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ν₀ A ≤ 1 * ν₀ A :=
      mul_le_mul_left (by norm_num) _
    _ = ν₀ A := one_mul _

/-- A half-retained measure has half the original mass, with the original
denominator kept in both the product and the actual occupation. -/
theorem half_retention_original_denominator (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (ν₀ : Measure Horizontal) [IsFiniteMeasure ν₀] (positive : 0 < ν₀.real univ) :
    (parameterProduct ((1 / 2 : ℝ≥0) • ν₀)).real univ / ν₀.real univ = 1 / 2 ∧
      (occupation g₀ g₁ s ((1 / 2 : ℝ≥0) • ν₀)).real univ / ν₀.real univ = 1 / 2 ∧
      (occupation g₀ g₁ s ((1 / 2 : ℝ≥0) • ν₀)).real univ / ν₀.real univ ≤ 1 := by
  have original := occupation_original_mass_fraction g₀ g₁ s ν₀
    ((1 / 2 : ℝ≥0) • ν₀) positive (half_retained ν₀)
  have product := (physical_real_mass_scaling g₀ g₁ s ν₀ (1 / 2)).1
  have occupation := (physical_real_mass_scaling g₀ g₁ s ν₀ (1 / 2)).2
  have nonzero : ν₀.real univ ≠ 0 := ne_of_gt positive
  refine ⟨?_, ?_, original.2⟩
  · rw [product]
    norm_num
    field_simp
  · rw [occupation]
    norm_num
    field_simp

theorem half_retention_omission (ν₀ : Measure Horizontal) [IsFiniteMeasure ν₀] :
    parameterProduct (ν₀ - (1 / 2 : ℝ≥0) • ν₀) +
      parameterProduct ((1 / 2 : ℝ≥0) • ν₀) = parameterProduct ν₀ :=
  parameterProduct_omission ν₀ _ (half_retained ν₀)

/-- Identical endpoints reduce the actual product pushforward to the actual hit. -/
theorem identical_endpoint_occupation (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) (ν : Measure Horizontal) [SFinite ν] :
    occupation g g s ν = Measure.map (hit g s) ν := by
  have joint : jointSweep g g s = hit g s ∘ Prod.snd := by
    funext z
    dsimp only [jointSweep, sweep, Function.comp_def]
    module
  rw [occupation, joint, ← Measure.map_map (hit_measurable g s) measurable_snd,
    parameterProduct, Measure.map_snd_prod, unitParameter_univ, one_smul]

theorem identical_endpoint_lintegral (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) (ν : Measure Horizontal) [SFinite ν]
    (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation g g s ν) = ∫⁻ u, q (hit g s u) ∂ν := by
  rw [identical_endpoint_occupation, lintegral_map hq (hit_measurable g s)]

private def flatZero : GraphData (fun _ => 0) (fun _ => 0) 0 0 1 2 where
  camera_pos := by norm_num
  ordered := by norm_num
  lower_bound := by intro X; norm_num
  upper_bound := by intro X; norm_num
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def flatOne : GraphData (fun _ => 1) (fun _ => 0) 0 0 1 2 where
  camera_pos := by norm_num
  ordered := by norm_num
  lower_bound := by intro X; norm_num
  upper_bound := by intro X; norm_num
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def diskSensor : SensorRegion 0 2 where
  aperture := 0
  region := Metric.closedBall 0 1
  measurable := measurableSet_closedBall
  a0 := 1 / 2
  look := by
    intro u hu
    have bound : ‖u‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    change ‖u - 0‖ / 2 ≤ (1 / 2 : ℝ)
    simp only [sub_zero]
    linarith
  contraction := by norm_num

private theorem flat_zero_hit {u : Horizontal} (hu : u ∈ diskSensor.region) :
    hit flatZero diskSensor u = u := by
  simpa [rayFactor, diskSensor] using hit_ray flatZero diskSensor hu

private theorem flat_one_hit {u : Horizontal} (hu : u ∈ diskSensor.region) :
    hit flatOne diskSensor u = (1 / 2 : ℝ) • u := by
  have actual := hit_ray flatOne diskSensor hu
  norm_num [rayFactor, diskSensor] at actual ⊢
  exact actual

private theorem flat_sweep {u : Horizontal} (hu : u ∈ diskSensor.region) (τ : ℝ) :
    sweep flatZero flatOne diskSensor τ u = (1 - τ / 2) • u := by
  unfold sweep
  rw [flat_zero_hit hu, flat_one_hit hu]
  module

theorem flat_zero_occupation_identity :
    occupation flatZero flatZero diskSensor (volume.restrict diskSensor.region) =
      volume.restrict diskSensor.region := by
  letI := sensor_volume_finite flatZero diskSensor
  rw [identical_endpoint_occupation]
  calc
    _ = Measure.map id (volume.restrict diskSensor.region) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem diskSensor.measurable] with u hu
      exact flat_zero_hit hu
    _ = _ := Measure.map_id

theorem flat_one_occupation_dilation :
    occupation flatOne flatOne diskSensor (volume.restrict diskSensor.region) =
      Measure.map (fun u : Horizontal => (1 / 2 : ℝ) • u)
        (volume.restrict diskSensor.region) := by
  letI := sensor_volume_finite flatOne diskSensor
  rw [identical_endpoint_occupation]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem diskSensor.measurable] with u hu
  exact flat_one_hit hu

theorem flat_occupation_lintegral (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation flatZero flatOne diskSensor (volume.restrict diskSensor.region)) =
      ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ u in diskSensor.region, q ((1 - τ / 2) • u) := by
  letI := sensor_volume_finite flatZero diskSensor
  rw [occupation_lintegral flatZero flatOne diskSensor _ q hq]
  apply lintegral_congr_ae
  filter_upwards with τ
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem diskSensor.measurable] with u hu
  rw [flat_sweep hu]

private theorem boundary_atom_member : axis 0 ∈ diskSensor.region := by
  change axis 0 ∈ Metric.closedBall 0 1
  simp [Metric.mem_closedBall, dist_zero_right, axis, PiLp.norm_single]

theorem boundary_atom_product_identity :
    parameterProduct (Measure.dirac (axis 0)) =
      Measure.map (fun τ : ℝ => (τ, axis 0)) unitParameter := by
  exact Measure.prod_dirac _

theorem boundary_atom_identical_occupation :
    occupation flatZero flatZero diskSensor (Measure.dirac (axis 0)) =
      Measure.dirac (axis 0) := by
  rw [identical_endpoint_occupation, Measure.map_dirac', flat_zero_hit boundary_atom_member]
  exact hit_measurable flatZero diskSensor

theorem boundary_atom_sweep_lintegral (q : Horizontal → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ X, q X ∂occupation flatZero flatOne diskSensor (Measure.dirac (axis 0))) =
      ∫⁻ τ in Icc (0 : ℝ) 1, q ((1 - τ / 2) • axis 0) := by
  rw [occupation_lintegral flatZero flatOne diskSensor _ q hq]
  apply lintegral_congr_ae
  filter_upwards with τ
  rw [lintegral_dirac, flat_sweep boundary_atom_member]

theorem boundary_atom_mass_represented :
    (parameterProduct (Measure.dirac (axis 0))).real univ = 1 ∧
      (occupation flatZero flatOne diskSensor (Measure.dirac (axis 0))).real univ = 1 := by
  simp [parameterProduct_real_mass, occupation_real_mass]

/-- A sensor atom cannot satisfy a finite area-density hypothesis, even though
its actual product and occupation carry its full mass. -/
theorem boundary_atom_no_finite_area_domination (H : ℝ≥0) :
    ¬ Measure.dirac (axis 0) ≤ H • volume.restrict diskSensor.region := by
  intro density
  have null : volume.restrict diskSensor.region {axis 0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton (axis 0))
  have impossible := density {axis 0}
  simp [Measure.smul_apply, null] at impossible

theorem boundary_atom_occupation_no_finite_area_domination (H : ℝ≥0) :
    ¬ occupation flatZero flatZero diskSensor (Measure.dirac (axis 0)) ≤ H • volume := by
  rw [boundary_atom_identical_occupation]
  intro density
  have impossible := density {axis 0}
  simp [Measure.smul_apply] at impossible

theorem boundary_atom_original_denominator :
    (occupation flatZero flatOne diskSensor (Measure.dirac (axis 0))).real univ /
      ((2 : ℝ≥0) • Measure.dirac (axis 0)).real univ = 1 / 2 := by
  norm_num [occupation_real_mass]

end
end Navier.Semantics.FreeSurfacePerspectiveRadialOccupationRegressions
