import Navier.Semantics.FreeSurfacePerspectiveRadialSweep

/-! Actual-hit controls for the fixed radial sweep, and a non-radial collapse
which shows why positive endpoint determinants alone are insufficient. -/

namespace Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions

open Set MeasureTheory TractionCapBoundary FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectiveRadialSweep
  FreeSurfacePerspectiveRadialSweepAlgebra
open scoped NNReal ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {η η₀ η₁ : Horizontal → ℝ} {gradient gradient₀ gradient₁ : Horizontal → Horizontal}
  {P : ℝ≥0} {lower upper D : ℝ}

theorem endpoints (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D) (u : Horizontal) :
    sweep g₀ g₁ s 0 u = hit g₀ s u ∧ sweep g₀ g₁ s 1 u = hit g₁ s u := by
  simp [sweep]

theorem identical_endpoints (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) (τ : ℝ) (u : Horizontal) : sweep g g s τ u = hit g s u := by
  unfold sweep
  module

theorem identical_endpoint_derivatives (g : GraphData η gradient P lower upper D)
    (s : SensorRegion P D) (τ : ℝ) (u : Horizontal) :
    sweepDerivative g g s τ u = hitDerivative g s u := by
  unfold sweepDerivative
  module

theorem axis_hit (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D)
    (axis_member : s.aperture ∈ s.region) (τ : ℝ) :
    sweep g₀ g₁ s τ s.aperture = s.aperture := by
  rw [sweep_ray g₀ g₁ s τ axis_member]
  simp

theorem axis_derivative (g₀ : GraphData η₀ gradient₀ P lower upper D)
    (g₁ : GraphData η₁ gradient₁ P lower upper D) (s : SensorRegion P D) (τ : ℝ) :
    sweepDerivative g₀ g₁ s τ s.aperture =
      sweepFactor g₀ g₁ s τ s.aperture • ContinuousLinearMap.id ℝ Horizontal := by
  ext x i
  simp [sweepDerivative, hitDerivative, sweepFactor, rayDot]
  ring

private def flatZero : GraphData (fun _ => 0) (fun _ => 0) 0 0 1 2 where
  camera_pos := by norm_num
  ordered := by norm_num
  lower_bound := by intro X; norm_num
  upper_bound := by intro X; norm_num
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def flatOne : GraphData (fun _ => 1) (fun _ => 0) 0 0 1 2 where
  camera_pos := by norm_num
  ordered := by norm_num
  lower_bound := by intro X; norm_num
  upper_bound := by intro X; norm_num
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def diskSensor : SensorRegion 0 2 where
  aperture := 0
  region := Metric.closedBall 0 1
  measurable := measurableSet_closedBall
  a0 := 1/2
  look := by
    intro u hu
    have bound : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    change ‖u-0‖/2 ≤ (1/2:ℝ)
    simp only [sub_zero]
    linarith
  contraction := by norm_num

theorem flat_zero_hit {u : Horizontal} (hu : u ∈ diskSensor.region) :
    hit flatZero diskSensor u = u := by
  simpa [rayFactor, diskSensor] using hit_ray flatZero diskSensor hu

theorem flat_one_hit {u : Horizontal} (hu : u ∈ diskSensor.region) :
    hit flatOne diskSensor u = (1/2:ℝ) • u := by
  have actual := hit_ray flatOne diskSensor hu
  norm_num [rayFactor, diskSensor] at actual ⊢
  exact actual

theorem flat_sweep {u : Horizontal} (hu : u ∈ diskSensor.region) (τ : ℝ) :
    sweep flatZero flatOne diskSensor τ u = (1-τ/2) • u := by
  unfold sweep
  rw [flat_zero_hit hu, flat_one_hit hu]
  module

theorem flat_sweep_derivative (u : Horizontal) (τ : ℝ) :
    sweepDerivative flatZero flatOne diskSensor τ u =
      (1-τ/2) • ContinuousLinearMap.id ℝ Horizontal := by
  ext x i
  simp [sweepDerivative, hitDerivative, rayFactor, rayDot]
  ring

theorem flat_midpoint_determinant (u : Horizontal) :
    (sweepDerivative flatZero flatOne diskSensor (1/2) u).det = 9/16 := by
  rw [flat_sweep_derivative]
  have algebra := radialDerivative_det (3/4) (0:Horizontal) 0
  norm_num [radialDerivative] at algebra ⊢
  exact algebra

theorem flat_original_area_bound (τ : ℝ) (hτ : τ ∈ Icc 0 1) (q : Horizontal → ℝ≥0∞) :
    (∫⁻ u in diskSensor.region, q (sweep flatZero flatOne diskSensor τ u)) ≤
      4 * ∫⁻ X in sweep flatZero flatOne diskSensor τ '' diskSensor.region, q X := by
  have result := lintegral_sweep_le flatZero flatOne diskSensor hτ q
  norm_num [jPlus, diskSensor] at result
  exact result

private theorem axis_norm : ‖axis 0‖ = 1 := by simp [axis, PiLp.norm_single]

private theorem axis_member : axis 0 ∈ diskSensor.region := by
  change axis 0 ∈ Metric.closedBall 0 1
  simp only [Metric.mem_closedBall, dist_zero_right, axis_norm, le_refl]

theorem closed_boundary_within_derivative :
    HasFDerivWithinAt (hit flatZero diskSensor) (ContinuousLinearMap.id ℝ Horizontal)
      diskSensor.region (axis 0) := by
  have result := hit_hasFDerivWithinAt flatZero diskSensor axis_member
  simpa [hitDerivative, rayFactor, rayDot] using result

/-- The zero extension jumps at the closed sensor boundary. A full derivative
there would be unsound, although the within derivative above is valid. -/
theorem closed_boundary_not_continuous : ¬ ContinuousAt (hit flatZero diskSensor) (axis 0) := by
  intro continuous
  obtain ⟨δ, positive, nearby⟩ := Metric.continuousAt_iff.mp continuous 1 (by norm_num)
  let v : Horizontal := (1+δ/2) • axis 0
  have off : v ∉ diskSensor.region := by
    change v ∉ Metric.closedBall 0 1
    simp only [Metric.mem_closedBall, dist_zero_right, v, norm_smul, Real.norm_eq_abs,
      axis_norm, mul_one, not_le]
    rw [abs_of_pos (by linarith : 0 < 1+δ/2)]
    linarith
  have difference : v-axis 0 = (δ/2) • axis 0 := by dsimp only [v]; module
  have close : dist v (axis 0) < δ := by
    rw [dist_eq_norm, difference, norm_smul, Real.norm_eq_abs, axis_norm, mul_one,
      abs_of_pos (by linarith : 0 < δ/2)]
    linarith
  have impossible := nearby close
  rw [hit, dif_neg off, flat_zero_hit axis_member] at impossible
  simp only [dist_zero_left, axis_norm, lt_self_iff_false] at impossible

theorem closed_boundary_no_full_derivative (L : Horizontal →L[ℝ] Horizontal) :
    ¬ HasFDerivAt (hit flatZero diskSensor) L (axis 0) :=
  fun derivative => closed_boundary_not_continuous derivative.continuousAt

private def gapSensor : SensorRegion 0 2 where
  aperture := 0
  region := {(1/2:ℝ) • axis 0, axis 0}
  measurable := (measurableSet_singleton _).union (measurableSet_singleton _)
  a0 := diskSensor.a0
  look := by
    intro u hu
    apply diskSensor.look u
    rcases Set.mem_insert_iff.mp hu with same | same
    · rw [same]
      change (1/2:ℝ) • axis 0 ∈ Metric.closedBall 0 1
      norm_num [Metric.mem_closedBall, dist_zero_right, norm_smul, axis_norm]
    · rw [Set.mem_singleton_iff.mp same]
      exact axis_member
  contraction := diskSensor.contraction

theorem disconnected_radial_order (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
    sweepFactor flatZero flatOne gapSensor τ ((1/2:ℝ) • axis 0) <
      2*sweepFactor flatZero flatOne gapSensor τ (axis 0) := by
  apply sweep_radial_order flatZero flatOne gapSensor hτ
    (by simp [gapSensor]) (by simp [gapSensor]) (by norm_num : (1:ℝ) < 2)
  change axis 0-0 = (2:ℝ) • ((1/2:ℝ) • axis 0-0)
  module

theorem disconnected_sweep_injective (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
    InjOn (sweep flatZero flatOne gapSensor τ) gapSensor.region :=
  sweep_injOn flatZero flatOne gapSensor hτ

theorem constant_anchor :
    jPlus (1/4) (8/5) 2 (3/5) = 115/4 ∧
      (jPlus (1/4) (8/5) 2 (3/5))⁻¹ = 4/115 ∧ (1:ℝ) < 19/17 := by
  norm_num [jPlus]

/-- Opposite planar maps preserve orientation in dimension two but collapse
under midpoint interpolation. They do not have the shared positive-ray structure. -/
theorem positive_endpoint_determinants_can_collapse :
    (ContinuousLinearMap.id ℝ Horizontal).det = 1 ∧
      ((-1:ℝ) • ContinuousLinearMap.id ℝ Horizontal).det = 1 ∧
      ((1/2:ℝ) • ContinuousLinearMap.id ℝ Horizontal +
        (1/2:ℝ) • ((-1:ℝ) • ContinuousLinearMap.id ℝ Horizontal)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [radialDerivative] using radialDerivative_det 1 (0:Horizontal) 0
  · simpa [radialDerivative] using radialDerivative_det (-1) (0:Horizontal) 0
  · module

theorem nonradial_midpoint_not_injective :
    ¬ Function.Injective (fun X : Horizontal => (1/2:ℝ) • X+(1/2:ℝ) • (-X)) := by
  intro injective
  have same : (1/2:ℝ) • (0:Horizontal)+(1/2:ℝ) • (-(0:Horizontal)) =
      (1/2:ℝ) • axis 0+(1/2:ℝ) • (-(axis 0)) := by module
  have equal := congrArg (fun X : Horizontal => X 0) (injective same)
  norm_num [axis] at equal

end
end Navier.Semantics.FreeSurfacePerspectiveRadialSweepRegressions
