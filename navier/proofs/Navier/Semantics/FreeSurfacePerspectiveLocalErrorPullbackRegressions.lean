import Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullback
import Navier.Semantics.FreeSurfacePerspectivePullbackRegressions

/-! A positive-area, nonzero-height comparison and original-mass accounting.
The cell-factor checks exercise scaling, not a new multi-cell scene cover. -/

namespace Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectivePullbackCells
  FreeSurfacePerspectiveLocalErrorPullback
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def raised : GraphData (fun _ => 1) (fun _ => 0) 0 1 1 4 where
  camera_pos := by norm_num
  ordered := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def flat : GraphData (fun _ => 0) (fun _ => 0) 0 0 0 4 where
  camera_pos := by norm_num
  ordered := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def disk : SensorRegion 0 4 where
  aperture := 0
  region := Metric.closedBall 0 2
  measurable := measurableSet_closedBall
  a0 := 1/2
  look := by
    intro u hu
    have bound : ‖u‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    change ‖u-0‖/4 ≤ (1/2:ℝ)
    simp only [sub_zero]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by linarith)
  contraction := by norm_num

private theorem contract : (disk.a0:ℝ)*(0:ℝ≥0) < 1 := by norm_num

private theorem cover : CellCover 1 ({0}:Finset Horizontal) (selected disk.aperture 4 (fun _ => 1) disk.region) := by
  classical
  intro X hX
  have sensor : ‖(4/3:ℝ) • X‖ ≤ 2 := by
    norm_num [selected,inverseChart,disk] at hX
    exact hX
  rw [norm_smul,Real.norm_eq_abs] at sensor
  have bound : ‖X‖ ≤ 3/2 := by norm_num at sensor; linarith
  apply mem_iUnion₂.mpr
  refine ⟨0,by simp,?_⟩
  change X-0 ∈ physicalCell 1
  rw [sub_zero,physicalCell_coordinates (by norm_num : (0:ℝ)<1)]
  intro i
  have coordinate : |X i| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X i
  have ends := abs_le.mp (coordinate.trans bound)
  constructor <;> nlinarith [Real.pi_gt_three]

private theorem periodic : PeriodicPhysical 1 (fun _ : Horizontal => ((1:ℝ)-0)^2) := by
  intro i X
  rfl

private def sensorMeasure : Measure Horizontal := volume.restrict disk.region

private instance sensor_finite : IsFiniteMeasure sensorMeasure := by
  constructor
  rw [sensorMeasure,Measure.restrict_apply_univ]
  exact (isCompact_closedBall (0:Horizontal) (2:ℝ)).measure_lt_top

private theorem sensor_positive : 0 < sensorMeasure.real univ := by
  apply ENNReal.toReal_pos
  · have positive := Metric.measure_closedBall_pos (volume:Measure Horizontal) (0:Horizontal)
      (by norm_num : (0:ℝ)<2)
    simpa [sensorMeasure,disk] using positive.ne'
  · exact measure_ne_top _ _

private def error (u : Horizontal) : ℝ :=
  ‖surfacePoint raised disk u-surfacePoint flat (candidateSensor disk contract) u‖^2

private theorem error_integrable : Integrable error sensorMeasure :=
  squared_error_integrable (by norm_num) raised flat disk contract {0} cover sensorMeasure 1 (by
    simp [sensorMeasure])

private theorem error_at_least_one {u : Horizontal} (hu : u ∈ disk.region) : 1 ≤ error u := by
  have actualRoot := (primaryHeight_spec (cameraAdmission raised disk u hu)).2
  have candidateRoot := (primaryHeight_spec (cameraAdmission flat (candidateSensor disk contract) u hu)).2
  have actualHeight : primaryHeight (cameraAdmission raised disk u hu) = 1 := by
    simpa [FreeSurfacePerspectiveCamera.residual] using sub_eq_zero.mp actualRoot
  have candidateHeight : primaryHeight (cameraAdmission flat (candidateSensor disk contract) u hu) = 0 := by
    simpa [FreeSurfacePerspectiveCamera.residual] using sub_eq_zero.mp candidateRoot
  have coordinate := PiLp.norm_apply_le
    (surfacePoint raised disk u-surfacePoint flat (candidateSensor disk contract) u) 2
  rw [surfacePoint_eq_primary raised disk hu,
    surfacePoint_eq_primary flat (candidateSensor disk contract) hu] at coordinate
  simp only [PiLp.sub_apply,primaryPoint,lift_vertical,actualHeight,candidateHeight,
    sub_zero,Real.norm_eq_abs,abs_one] at coordinate
  unfold error
  rw [surfacePoint_eq_primary raised disk hu,
    surfacePoint_eq_primary flat (candidateSensor disk contract) hu]
  have squared := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) coordinate 2
  simpa only [primaryPoint,actualHeight,candidateHeight,one_pow] using squared

/-- Nonzero displacement on a positive-area sensor has an actual finite
integral bound. The transported mean error is one, rather than a zero fixture. -/
theorem positive_area_nonzero_displacement :
    0 < sensorMeasure.real univ ∧
    sensorMeasure.real univ ≤ ∫ u, error u ∂sensorMeasure ∧
    (∫ u, error u ∂sensorMeasure) ≤ (20/9:ℝ)*fundamentalArea 1 := by
  have lower := integral_mono_ae (integrable_const (1:ℝ)) error_integrable
    (by
      filter_upwards [ae_restrict_mem disk.measurable] with u hu
      exact error_at_least_one hu)
  have upper := squared_error_integral_le (by norm_num : (0:ℝ)<1) raised flat disk contract {0}
    cover periodic sensorMeasure 1 (by simp [sensorMeasure])
  refine ⟨sensor_positive,?_,?_⟩
  · simpa using lower
  · norm_num [error,geometryFactor,positionFactor,jPlus,disk] at upper ⊢
    exact upper

/-- Multiplying original and compared weights by seven cancels only against
the equally scaled original mass. -/
theorem seven_weight_normalization :
    (∫ u, error u ∂((7:ℝ≥0) • sensorMeasure)) / ((7:ℝ≥0) • sensorMeasure).real univ =
      (∫ u, error u ∂sensorMeasure) / sensorMeasure.real univ := by
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,measureReal_nnreal_smul_apply]
  norm_num
  ring

/-- Partial comparison remains normalized by five original copies, not the
two retained copies. -/
theorem partial_retention_original_denominator :
    (∫ u, error u ∂((2:ℝ≥0) • sensorMeasure)) / ((5:ℝ≥0) • sensorMeasure).real univ =
      (2/5:ℝ) * ((∫ u, error u ∂sensorMeasure) / sensorMeasure.real univ) ∧
    (∫ u, error u ∂((2:ℝ≥0) • sensorMeasure)) / ((5:ℝ≥0) • sensorMeasure).real univ ≤
      ((2:ℝ)*(20/9)*fundamentalArea 1) / ((5:ℝ≥0) • sensorMeasure).real univ := by
  have originalPositive : 0 < ((5:ℝ≥0) • sensorMeasure).real univ := by
    simpa using mul_pos (by norm_num : (0:ℝ)<5) sensor_positive
  have compared : (2:ℝ≥0) • sensorMeasure ≤ (5:ℝ≥0) • sensorMeasure :=
    Measure.le_iff'.mpr (fun A => by
      change (2:ℝ≥0∞)*sensorMeasure A ≤ 5*sensorMeasure A
      gcongr
      norm_num)
  have upper := original_normalized_squared_error_le (by norm_num : (0:ℝ)<1)
    raised flat disk contract {0} cover periodic ((5:ℝ≥0) • sensorMeasure)
    ((2:ℝ≥0) • sensorMeasure) originalPositive compared 2 (by simp [sensorMeasure])
  constructor
  · rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,measureReal_nnreal_smul_apply]
    norm_num
    ring
  · norm_num [error,geometryFactor,positionFactor,jPlus,disk] at upper ⊢
    convert upper using 1
    first | rfl | ring

theorem zero_compared_mass :
    (∫ u, error u ∂(0:Measure Horizontal)) / sensorMeasure.real univ = 0 ∧
    (∫ u, error u ∂(0:Measure Horizontal)) / sensorMeasure.real univ ≤ 0 := by
  have bound := original_normalized_squared_error_le (by norm_num : (0:ℝ)<1)
    raised flat disk contract {0} cover periodic sensorMeasure 0 sensor_positive bot_le 0 (by simp)
  simpa only [integral_zero_measure,zero_div,NNReal.coe_zero,zero_mul] using
    And.intro (by simp : (∫ u, error u ∂(0:Measure Horizontal)) / sensorMeasure.real univ = 0) bound

/-- A sensor atom cannot enter the area-dominated compared component. -/
theorem sensor_atom_not_area_dominated (H : ℝ≥0) :
    ¬ Measure.dirac (0:Horizontal) ≤ H • volume.restrict disk.region := by
  intro density
  have singleton := Measure.le_iff'.mp density ({0}:Set Horizontal)
  have zeroArea : (volume.restrict disk.region) ({0}:Set Horizontal) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (by simp)
  norm_num [Measure.smul_apply,zeroArea] at singleton

/-- Explicit count and physical area factors remain in the composed constant.
The adopted cell regressions separately prove two-cell coverage and seams. -/
theorem two_cells_and_physical_scale :
    geometryFactor 0 0 1 4 (1/2) 3 ({0,axis 0}:Finset Horizontal) =
      (40/9:ℝ)*fundamentalArea 3 ∧
    fundamentalArea 3 = 9*fundamentalArea 1 := by
  have ne : (0:Horizontal) ≠ axis 0 := by
    intro same
    have coordinate := congrArg (fun X : Horizontal => X 0) same
    norm_num [axis] at coordinate
  constructor
  · norm_num [geometryFactor,positionFactor,jPlus,ne]
  · unfold fundamentalArea
    ring

end
end Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.positive_area_nonzero_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.positive_area_nonzero_displacement
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.seven_weight_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.seven_weight_normalization
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.partial_retention_original_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.partial_retention_original_denominator
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.zero_compared_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.zero_compared_mass
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.sensor_atom_not_area_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.sensor_atom_not_area_dominated
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.two_cells_and_physical_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorPullbackRegressions.two_cells_and_physical_scale
