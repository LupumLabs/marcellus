import Navier.Semantics.FreeSurfacePerspectivePullback

/-! Observable checks for nonlinear perspective area, physical scales and full
periodic-cell coverage. These are pure mathematical regressions, not scene or
radiance certificates. -/

namespace Navier.Semantics.FreeSurfacePerspectivePullbackRegressions

open Set MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfaceOpticalHeight
  FreeSurfacePerspectivePullback FreeSurfacePerspectivePullbackCells
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def flat : GraphData (fun _ => 1) (fun _ => 0) 0 1 1 4 where
  camera_pos := by norm_num
  ordered := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) X
  continuous_gradient := continuous_const
  slope := by intro X; simp

private def diskSensor : SensorRegion 0 4 where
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

theorem flat_chart (X : Horizontal) : inverseChart 0 4 (fun _ => 1) X = (4/3:ℝ) • X := by
  norm_num [inverseChart]

theorem flat_jacobian (X : Horizontal) :
    (chartDerivative 0 4 (fun _ => 1) (fun _ => 0) X).det = 16/9 := by
  rw [chartDerivative_det flat]
  norm_num

theorem flat_actual_hit {u : Horizontal} (hu : u ∈ diskSensor.region) :
    hit flat diskSensor u = (3/4:ℝ) • u := by
  have chart : inverseChart diskSensor.aperture 4 (fun _ => 1) ((3/4:ℝ) • u) = u := by
    change inverseChart 0 4 (fun _ => 1) ((3/4:ℝ) • u) = u
    rw [flat_chart,smul_smul]
    norm_num
  have member : (3/4:ℝ) • u ∈ selected diskSensor.aperture 4 (fun _ => 1) diskSensor.region := by
    change inverseChart _ _ _ _ ∈ diskSensor.region
    rwa [chart]
  simpa only [chart] using hit_inverseChart flat diskSensor member

theorem nonzero_perspective :
    axis 0 ∈ diskSensor.region ∧
    raySlope (sensorCamera flat diskSensor (axis 0)) = (1/4:ℝ) • axis 0 ∧
    raySlope (sensorCamera flat diskSensor (axis 0)) ≠ 0 := by
  have normAxis : ‖axis 0‖ = 1 := by simp [axis,PiLp.norm_single]
  constructor
  · change axis 0 ∈ Metric.closedBall 0 2
    simpa only [Metric.mem_closedBall,dist_zero_right,normAxis] using (by norm_num : (1:ℝ) ≤ 2)
  constructor
  · simp [raySlope,sensorCamera,diskSensor]
  · intro equal
    have coord := congrArg (fun X : Horizontal => X 0) equal
    norm_num [raySlope,sensorCamera,diskSensor,axis] at coord

theorem flat_selected_jacobian_sharp {X : Horizontal}
    (hX : X ∈ selected diskSensor.aperture 4 (fun _ => 1) diskSensor.region) :
    (chartDerivative diskSensor.aperture 4 (fun _ => 1) (fun _ => 0) X).det =
      jPlus 0 1 4 diskSensor.a0 := by
  have _bounds := selected_jacobian_bounds flat diskSensor hX
  change (chartDerivative 0 4 (fun _ => 1) (fun _ => 0) X).det = _
  rw [flat_jacobian]
  norm_num [jPlus,diskSensor]

private theorem flat_cover : CellCover 1 ({0} : Finset Horizontal)
    (selected diskSensor.aperture 4 (fun _ => 1) diskSensor.region) := by
  classical
  intro X hX
  have image := hit_inverseChart flat diskSensor hX
  have actual := flat_actual_hit hX
  rw [image] at actual
  have sensorBound : ‖inverseChart diskSensor.aperture 4 (fun _ => 1) X‖ ≤ 2 := by
    simpa only [selected,mem_preimage,diskSensor,Metric.mem_closedBall,dist_zero_right] using hX
  have normBound : ‖X‖ ≤ 3/2 := by
    rw [actual,norm_smul,Real.norm_eq_abs]
    norm_num
    linarith
  apply mem_iUnion₂.mpr
  refine ⟨0,by simp,?_⟩
  change X-0 ∈ physicalCell 1
  rw [sub_zero,physicalCell_coordinates (by norm_num : (0:ℝ)<1)]
  intro i
  have coordinate : |X i| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X i
  have ends := abs_le.mp (coordinate.trans normBound)
  constructor <;> nlinarith [Real.pi_gt_three]

theorem flat_disk_periodic_pullback (f : Horizontal → ℝ) (hf : Continuous f)
    (nonnegative : ∀ X, 0 ≤ f X) (periodic : PeriodicPhysical 1 f) :
    (∫ u in diskSensor.region, f (hit flat diskSensor u)) ≤
      (16/9:ℝ)*fundamentalArea 1*
      (∫ x, f (physicalPoint 1 x) ∂TractionCapStationaryMoments.area) := by
  have bound := periodic_pullback_le (by norm_num : (0:ℝ)<1) flat diskSensor {0} flat_cover
    f hf nonnegative periodic
  norm_num [jPlus,diskSensor] at bound ⊢
  exact bound

theorem physical_area_scaling (L0 : ℝ) :
    fundamentalArea L0 = 4*Real.pi^2*L0^2 := by
  unfold fundamentalArea TractionCapStationaryMoments.period
  ring

private def shift (L0 : ℝ) : Horizontal := (2*Real.pi*L0) • axis 0
private def twoCells (L0 : ℝ) : Finset Horizontal := {0,shift L0}
private def doubleStrip (L0 : ℝ) : Set Horizontal :=
  {X | -Real.pi*L0 < X 0 ∧ X 0 ≤ 3*Real.pi*L0 ∧
    -Real.pi*L0 < X 1 ∧ X 1 ≤ Real.pi*L0}

theorem two_cell_cover {L0 : ℝ} (hL : 0 < L0) : CellCover L0 (twoCells L0) (doubleStrip L0) := by
  classical
  intro X hX
  rcases hX with ⟨left,right,bottom,top⟩
  by_cases side : X 0 ≤ Real.pi*L0
  · apply mem_iUnion₂.mpr
    refine ⟨0,by simp [twoCells],?_⟩
    change X-0 ∈ physicalCell L0
    rw [sub_zero,physicalCell_coordinates hL]
    intro i
    fin_cases i
    · exact ⟨left,side⟩
    · exact ⟨bottom,top⟩
  · apply mem_iUnion₂.mpr
    refine ⟨shift L0,by simp [twoCells],?_⟩
    change X-shift L0 ∈ physicalCell L0
    rw [physicalCell_coordinates hL]
    intro i
    fin_cases i
    · simpa [shift,axis] using
        (show -Real.pi*L0 < X 0-2*Real.pi*L0 ∧ X 0-2*Real.pi*L0 ≤ Real.pi*L0 from
          ⟨by linarith,by linarith⟩)
    · simpa [shift,axis] using And.intro bottom top

theorem two_cell_count {L0 : ℝ} (hL : 0 < L0) : (twoCells L0).card = 2 := by
  classical
  have ne : (0:Horizontal) ≠ shift L0 := by
    intro same
    have coord := congrArg (fun X : Horizontal => X 0) same
    have positive : 0 < 2*Real.pi*L0 := by positivity
    simp [shift,axis] at coord
    linarith
  simp [twoCells,ne]

theorem seam_owned_once {L0 : ℝ} (hL : 0 < L0) :
    (Real.pi*L0) • axis 0 ∈ translatedCell L0 0 ∧
    (Real.pi*L0) • axis 0 ∉ translatedCell L0 (shift L0) := by
  constructor
  · change (Real.pi*L0) • axis 0 - 0 ∈ physicalCell L0
    rw [sub_zero,physicalCell_coordinates hL]
    intro i
    fin_cases i
    · simpa [axis] using
        (show -Real.pi*L0 < Real.pi*L0 ∧ Real.pi*L0 ≤ Real.pi*L0 from
          ⟨by nlinarith [mul_pos Real.pi_pos hL],le_rfl⟩)
    · simpa [axis] using
        (show -Real.pi*L0 < 0 ∧ 0 ≤ Real.pi*L0 from
          ⟨by nlinarith [mul_pos Real.pi_pos hL],by positivity⟩)
  · intro hX
    have coords := (physicalCell_coordinates hL ((Real.pi*L0) • axis 0-shift L0)).mp hX
    have left := (coords 0).1
    simp [shift,axis] at left
    linarith

theorem multi_cell_integral {L0 : ℝ} (hL : 0 < L0)
    (f : Horizontal → ℝ) (hf : Continuous f) (nonnegative : ∀ X, 0 ≤ f X)
    (periodic : PeriodicPhysical L0 f) :
    (∫ X in doubleStrip L0, f X) ≤ 2*fundamentalArea L0*
      (∫ x, f (physicalPoint L0 x) ∂TractionCapStationaryMoments.area) := by
  have measurable : MeasurableSet (doubleStrip L0) := by
    have h0 : Measurable (fun X : Horizontal => X 0) :=
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).measurable
    have h1 : Measurable (fun X : Horizontal => X 1) :=
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).measurable
    unfold doubleStrip
    exact ((measurableSet_lt measurable_const h0).inter
      ((measurableSet_le h0 measurable_const).inter
        ((measurableSet_lt measurable_const h1).inter
          (measurableSet_le h1 measurable_const))))
  simpa only [two_cell_count hL,Nat.cast_ofNat] using
    integral_cover_le_normalized hL (twoCells L0) measurable (two_cell_cover hL) f hf nonnegative periodic

theorem zero_integrand (g : GraphData (fun _ => 1) (fun _ => 0) 0 1 1 4)
    (s : SensorRegion 0 4) : (∫ u in s.region, (fun _ : Horizontal => (0:ℝ)) (hit g s u)) = 0 := by simp

theorem zero_sensor_mass {η : Horizontal → ℝ} {gradient : Horizontal → Horizontal}
    {P : ℝ≥0} {lower upper D : ℝ} (g : GraphData η gradient P lower upper D) (s : SensorRegion P D)
    (emptyMass : (volume : Measure Horizontal) s.region = 0) (f : Horizontal → ℝ) :
    (∫ u in s.region, f (hit g s u)) = 0 := by
  rw [Measure.restrict_eq_zero.mpr emptyMass]
  simp

private def pointSensor : SensorRegion 0 4 where
  aperture := diskSensor.aperture
  region := {axis 0}
  measurable := measurableSet_singleton _
  a0 := diskSensor.a0
  look := by
    intro u hu
    have same : u = axis 0 := Set.mem_singleton_iff.mp hu
    subst u
    exact diskSensor.look _ nonzero_perspective.1
  contraction := diskSensor.contraction

theorem point_sensor_preserves_zero_area (f : Horizontal → ℝ) :
    (∫ u in pointSensor.region, f (hit flat pointSensor u)) = 0 :=
  zero_sensor_mass flat pointSensor (by simp [pointSensor]) f

private def curvedHeight (X : Horizontal) : ℝ := (1-Real.cos (X 0))/2
private def curvedGradient (X : Horizontal) : Horizontal := (Real.sin (X 0)/2) • axis 0

private def curved : GraphData curvedHeight curvedGradient (1/2) 0 1 4 where
  camera_pos := by norm_num
  ordered := by norm_num
  lower_bound := by intro X; dsimp [curvedHeight]; linarith [Real.cos_le_one (X 0)]
  upper_bound := by intro X; dsimp [curvedHeight]; linarith [Real.neg_one_le_cos (X 0)]
  below_camera := by norm_num
  derivative := by
    intro X
    have hc := (Real.hasDerivAt_cos (X 0)).comp_hasFDerivAt X (EuclideanSpace.proj (𝕜:=ℝ) 0).hasFDerivAt
    have hd := (hc.const_sub 1).const_mul (1/2:ℝ)
    convert! hd using 1
    · funext Z
      dsimp [curvedHeight]
      ring
    · ext v
      simp [curvedGradient,axis,PiLp.inner_apply]
      ring
  continuous_gradient := by unfold curvedGradient; fun_prop
  slope := by
    intro X
    simp only [curvedGradient,norm_smul,Real.norm_eq_abs]
    have normAxis : ‖axis 0‖ = 1 := by simp [axis,PiLp.norm_single]
    rw [normAxis,mul_one,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (X 0)) (by norm_num)

private def curvedSensor : SensorRegion (1/2) 4 where
  aperture := 0
  region := Metric.closedBall 0 6
  measurable := measurableSet_closedBall
  a0 := 3/2
  look := by
    intro u hu
    have bound : ‖u‖ ≤ 6 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    change ‖u-0‖/4 ≤ (3/2:ℝ)
    simp only [sub_zero]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by linarith)
  contraction := by norm_num

theorem curved_actual_primary_hit :
    hit curved curvedSensor (inverseChart 0 4 curvedHeight (Real.pi • axis 0)) = Real.pi • axis 0 := by
  apply hit_inverseChart curved curvedSensor
  change ‖inverseChart 0 4 curvedHeight (Real.pi • axis 0)-0‖ ≤ 6
  have normAxis : ‖axis 0‖ = 1 := by simp [axis,PiLp.norm_single]
  have height : curvedHeight (Real.pi • axis 0) = 1 := by norm_num [curvedHeight,axis]
  unfold inverseChart
  rw [height]
  simp only [zero_add,sub_zero,norm_smul,Real.norm_eq_abs,normAxis,abs_of_pos Real.pi_pos,mul_one]
  norm_num
  nlinarith [Real.pi_lt_four]

/-- One fixed perspective ray model admits a smooth bounded curved graph
whose inverse sensor chart violates the affine midpoint identity. Thus the
ray model's affine data alone cannot provide this nonlinear Jacobian. -/
theorem curved_chart_not_affine :
    inverseChart 0 4 curvedHeight (Real.pi • axis 0) ≠
      (1/2:ℝ) • (inverseChart 0 4 curvedHeight 0 +
        inverseChart 0 4 curvedHeight ((2*Real.pi) • axis 0)) := by
  intro same
  have coord := congrArg (fun X : Horizontal => X 0) same
  norm_num [inverseChart,curvedHeight,axis,Real.cos_two_pi] at coord
  nlinarith [Real.pi_pos]

theorem curved_jacobian_changes :
    (chartDerivative 0 4 curvedHeight curvedGradient 0).det = 1 ∧
    (chartDerivative 0 4 curvedHeight curvedGradient (Real.pi • axis 0)).det = 16/9 := by
  constructor <;> rw [chartDerivative_det curved]
  · norm_num [curvedHeight,curvedGradient]
  · norm_num [curvedHeight,curvedGradient,axis]

end
end Navier.Semantics.FreeSurfacePerspectivePullbackRegressions

/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_chart
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_jacobian
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_actual_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_actual_hit
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.nonzero_perspective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.nonzero_perspective
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_selected_jacobian_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_selected_jacobian_sharp
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_disk_periodic_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.flat_disk_periodic_pullback
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.physical_area_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.physical_area_scaling
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.two_cell_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.two_cell_cover
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.two_cell_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.two_cell_count
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.seam_owned_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.seam_owned_once
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.multi_cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.multi_cell_integral
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.zero_integrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.zero_integrand
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.zero_sensor_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.zero_sensor_mass
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.point_sensor_preserves_zero_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.point_sensor_preserves_zero_area
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_actual_primary_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_actual_primary_hit
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_chart_not_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_chart_not_affine
/-- info: 'Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_jacobian_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectivePullbackRegressions.curved_jacobian_changes
