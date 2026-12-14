import Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridge

/-! Actual two-label optical geometry, correlated aperture/time/exposure,
partial retention, and a separately charged unadmitted endpoint. -/

namespace Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions

open Set MeasureTheory ProbabilityTheory TractionCapBoundary FreeSurfacePerspectiveCamera
  FreeSurfaceOpticalHeight FreeSurfacePerspectivePullback FreeSurfacePerspectivePullbackCells
  FreeSurfacePerspectiveLocalErrorPullback FreeSurfacePerspectiveAcquisitionBridge
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def time : Bool → ℝ | false => 0 | true => 1
private def aperture : Bool → Horizontal | false => 0 | true => axis 0
private def height (i : Bool) : ℝ := 1+time i
private def density : Bool → ℝ≥0 | false => 2 | true => 3

private def raised (i : Bool) :
    GraphData (fun _ => height i) (fun _ => 0) 0 (height i) (height i) 4 where
  camera_pos := by norm_num
  ordered := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by cases i <;> norm_num [height,time]
  derivative := fun X => by simpa using hasFDerivAt_const (𝕜:=ℝ) (height i) X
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

private def sensor (i : Bool) : SensorRegion 0 4 where
  aperture := aperture i
  region := Metric.closedBall (aperture i) 2
  measurable := measurableSet_closedBall
  a0 := 1/2
  look := by
    intro u hu
    have bound : ‖u-aperture i‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hu
    change ‖u-aperture i‖/4 ≤ (1/2:ℝ)
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by linarith)
  contraction := by norm_num

private theorem contract (i : Bool) : ((sensor i).a0:ℝ)*(0:ℝ≥0) < 1 := by norm_num

private theorem cover (i : Bool) : CellCover 1 ({aperture i}:Finset Horizontal)
    (selected (sensor i).aperture 4 (fun _ => height i) (sensor i).region) := by
  classical
  intro X hX
  have sensorBound : ‖(4/(4-height i):ℝ) • (X-aperture i)‖ ≤ 2 := by
    simpa [selected,inverseChart,sensor,Metric.mem_closedBall,dist_eq_norm] using hX
  have bound : ‖X-aperture i‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs] at sensorBound
    cases i <;> norm_num [height,time] at sensorBound <;> linarith
  apply mem_iUnion₂.mpr
  refine ⟨aperture i,by simp,?_⟩
  change X-aperture i ∈ physicalCell 1
  rw [physicalCell_coordinates (by norm_num : (0:ℝ)<1)]
  intro j
  have coordinate : |(X-aperture i) j| ≤ ‖X-aperture i‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X-aperture i) j
  have ends := abs_le.mp (coordinate.trans bound)
  constructor <;> nlinarith [Real.pi_gt_three]

private def fiber (i : Bool) : OpticalFiber where
  eta := fun _ => height i
  zeta := fun _ => 0
  gradientEta := fun _ => 0
  gradientZeta := fun _ => 0
  pEta := 0
  pZeta := 0
  lowerEta := height i
  upperEta := height i
  lowerZeta := 0
  upperZeta := 0
  distance := 4
  length := 1
  length_pos := by norm_num
  actual := raised i
  candidate := flat
  sensor := sensor i
  candidate_contraction := contract i
  centers := {aperture i}
  cover := cover i
  periodic := by intro j X; rfl
  densityCeiling := density i

private def sensorMeasure (i : Bool) : Measure Horizontal :=
  volume.restrict (sensor i).region

private instance sensorMeasure_finite (i : Bool) : IsFiniteMeasure (sensorMeasure i) := by
  constructor
  rw [sensorMeasure,Measure.restrict_apply_univ]
  exact (isCompact_closedBall (aperture i) (2:ℝ)).measure_lt_top

private theorem sensorMeasure_positive (i : Bool) : 0 < (sensorMeasure i).real univ := by
  apply ENNReal.toReal_pos
  · have positive := Metric.measure_closedBall_pos (volume:Measure Horizontal) (aperture i)
      (by norm_num : (0:ℝ)<2)
    simpa [sensorMeasure,sensor] using positive.ne'
  · exact measure_ne_top _ _

private def labels : Measure Bool :=
  (2:ℝ≥0) • Measure.dirac false + Measure.dirac true

private instance labels_finite : IsFiniteMeasure labels := by unfold labels; infer_instance

private def conditional : Kernel Bool Horizontal where
  toFun i := density i • sensorMeasure i
  measurable' := measurable_of_finite _

private instance conditional_finite : IsFiniteKernel conditional := by
  apply isFiniteKernel_of_le (ν:=Kernel.const Bool
    (density false • sensorMeasure false + density true • sensorMeasure true))
  intro i
  cases i
  · exact Measure.le_add_right le_rfl
  · exact Measure.le_add_left le_rfl

private def error (z : Bool × Horizontal) : ℝ := (fiber z.1).squaredError z.2

private theorem error_measurable : Measurable error :=
  measurable_from_prod_countable_right (fun i => (fiber i).squaredError_measurable)

private theorem conditional_density (i : Bool) :
    conditional i ≤ (fiber i).densityCeiling • volume.restrict (fiber i).sensor.region := le_rfl

private theorem error_integrable : Integrable error (labels.compProd conditional) := by
  apply (Measure.integrable_compProd_iff error_measurable.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun i => (fiber i).squaredError_integrable _ (conditional_density i))
  · exact Integrable.of_finite

private theorem budget_value :
    (∫ i, (fiber i).bound ∂labels) = (620/9:ℝ)*fundamentalArea 1 := by
  have first : (fiber false).bound = (40/9:ℝ)*fundamentalArea 1 := by
    dsimp [OpticalFiber.bound,fiber,sensor,density,height,time]
    norm_num [geometryFactor,positionFactor,jPlus]
    ring
  have second : (fiber true).bound = (60:ℝ)*fundamentalArea 1 := by
    dsimp [OpticalFiber.bound,fiber,sensor,density,height,time]
    norm_num [geometryFactor,positionFactor,jPlus]
    ring
  rw [labels,integral_add_measure (by exact Integrable.of_finite)
    (by exact Integrable.of_finite),integral_smul_nnreal_measure]
  simp only [integral_dirac,first,second,NNReal.smul_def,smul_eq_mul]
  norm_num
  ring

private theorem optical_bound :
    (∫ z, error z ∂labels.compProd conditional) ≤ (620/9:ℝ)*fundamentalArea 1 := by
  have upper := squared_error_compProd_le labels conditional fiber
    (ae_of_all _ conditional_density) error_integrable Integrable.of_finite
  exact upper.trans_eq budget_value

private theorem joint_positive : 0 < (labels.compProd conditional).real univ := by
  have positive : 0 < (labels.compProd conditional) univ := by
    rw [Measure.compProd_apply MeasurableSet.univ]
    change 0 < ∫⁻ i, conditional i univ ∂labels
    rw [labels,lintegral_add_measure,lintegral_smul_measure]
    simp only [lintegral_dirac]
    have first : 0 < sensorMeasure false univ := by
      simpa [sensorMeasure,sensor] using
        Metric.measure_closedBall_pos (volume:Measure Horizontal) (aperture false)
          (by norm_num : (0:ℝ)<2)
    change 0 < (2:ℝ≥0∞)*(2*sensorMeasure false univ)+3*sensorMeasure true univ
    have term : 0 < (2:ℝ≥0∞)*(2*sensorMeasure false univ) := by
      simp only [ENNReal.mul_pos_iff]
      exact ⟨by norm_num,by norm_num,first⟩
    exact term.trans_le le_self_add
  exact ENNReal.toReal_pos positive.ne' (measure_ne_top _ _)

private theorem center_error (i : Bool) :
    (fiber i).squaredError (aperture i) = (height i)^2 := by
  have member : aperture i ∈ (sensor i).region := by simp [sensor]
  have actualRoot := (primaryHeight_spec (cameraAdmission (raised i) (sensor i) (aperture i) member)).2
  have candidateRoot := (primaryHeight_spec
    (cameraAdmission flat (candidateSensor (sensor i) (contract i)) (aperture i) member)).2
  have actualHeight : primaryHeight
      (cameraAdmission (raised i) (sensor i) (aperture i) member) = height i := by
    simpa [FreeSurfacePerspectiveCamera.residual] using sub_eq_zero.mp actualRoot
  have candidateHeight : primaryHeight
      (cameraAdmission flat (candidateSensor (sensor i) (contract i)) (aperture i) member) = 0 := by
    simpa [FreeSurfacePerspectiveCamera.residual] using sub_eq_zero.mp candidateRoot
  change ‖surfacePoint (raised i) (sensor i) (aperture i) -
    surfacePoint flat (candidateSensor (sensor i) (contract i)) (aperture i)‖^2 = _
  rw [surfacePoint_eq_primary (raised i) (sensor i) member,
    surfacePoint_eq_primary flat (candidateSensor (sensor i) (contract i)) member]
  simp only [primaryPoint,actualHeight,candidateHeight]
  rw [lift_sub,lift_norm_sq]
  simp [rayHorizontal,raySlope,sensorCamera,sensor,candidateSensor]

/-- Both labels have positive mass. Their time, aperture, conditional density,
and actual squared primary displacement differ together. -/
theorem correlated_two_label_optical_mixture :
    labels {false} = 2 ∧ labels {true} = 1 ∧
    time false = 0 ∧ time true = 1 ∧
    (fiber false).sensor.aperture = 0 ∧ (fiber true).sensor.aperture = axis 0 ∧
    (fiber false).densityCeiling = 2 ∧ (fiber true).densityCeiling = 3 ∧
    (fiber false).squaredError (aperture false) = 1 ∧
    (fiber true).squaredError (aperture true) = 4 ∧
    (∫ z, error z ∂labels.compProd conditional) ≤ (620/9:ℝ)*fundamentalArea 1 := by
  have first := center_error false
  have second := center_error true
  refine ⟨by norm_num [labels],by norm_num [labels],rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,optical_bound⟩
  · simpa only [height,time,add_zero,one_pow] using first
  · norm_num only [height,time] at second
    exact second

/-- The law has no cross pair despite positive mass at each corresponding
time and aperture. No product law was substituted for these labels. -/
theorem correlated_law_excludes_cross_pair :
    (labels.map (fun i => (time i,aperture i))) {(0,axis 0)} = 0 := by
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have ne : (0:Horizontal) ≠ axis 0 := by
    intro same
    have coordinate := congrArg (fun X : Horizontal => X 0) same
    norm_num [axis] at coordinate
  norm_num [labels,Measure.smul_apply,time,aperture,ne]

/-- Doubling original acquisition mass leaves the retained numerator alone.
The denominator is twice the retained joint mass. -/
theorem partial_retention_original_denominator :
    (∫ z, error z ∂labels.compProd conditional) /
        (labels.compProd (conditional+conditional)).real univ =
      (1/2:ℝ) * ((∫ z, error z ∂labels.compProd conditional) /
        (labels.compProd conditional).real univ) ∧
    (∫ z, error z ∂labels.compProd conditional) /
        (labels.compProd (conditional+conditional)).real univ ≤
      ((620/9:ℝ)*fundamentalArea 1) /
        (labels.compProd (conditional+conditional)).real univ := by
  have originalPositive : 0 < (labels.compProd (conditional+conditional)).real univ := by
    rw [Measure.compProd_add_right,measureReal_add_apply]
    linarith [joint_positive]
  have retained : labels.compProd conditional ≤ labels.compProd (conditional+conditional) := by
    rw [Measure.compProd_add_right]
    exact Measure.le_add_right le_rfl
  have bound := original_normalized_squared_error_le labels (conditional+conditional) conditional
    originalPositive retained fiber (ae_of_all _ conditional_density) error_integrable
      Integrable.of_finite
  constructor
  · rw [Measure.compProd_add_right,measureReal_add_apply]
    ring
  · simpa only [error,budget_value] using bound

private instance : MeasurableSpace (Option Bool) := ⊤

private instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ => trivial⟩

/-- This explicit embedding adds a label with no optical fiber. -/
private def admittedEmbedding (z : Bool × Horizontal) : Option Bool × Horizontal :=
  (some z.1,z.2)

private theorem admittedEmbedding_measurable : Measurable admittedEmbedding :=
  ((measurable_of_finite (fun i : Bool => some i)).comp measurable_fst).prod measurable_snd

private def extendedRetained : Measure (Option Bool × Horizontal) :=
  (labels.compProd conditional).map admittedEmbedding

private instance extendedRetained_finite : IsFiniteMeasure extendedRetained := by
  unfold extendedRetained
  infer_instance

private def endpoint : Option Bool × Horizontal := (none,0)
private def extendedTime : Option Bool → ℝ | none => 2 | some i => time i
private def chargedOriginal : Measure (Option Bool × Horizontal) :=
  Measure.dirac endpoint + extendedRetained

private instance chargedOriginal_finite : IsFiniteMeasure chargedOriginal := by
  unfold chargedOriginal
  infer_instance

private def actualExtendedError (z : Option Bool × Horizontal) : ℝ :=
  match z.1 with
  | none => 9
  | some i => (fiber i).squaredError z.2

private def comparedExtendedError (z : Option Bool × Horizontal) : ℝ :=
  match z.1 with
  | none => 0
  | some i => (fiber i).squaredError z.2

private theorem actualExtendedError_measurable : Measurable actualExtendedError := by
  apply measurable_from_prod_countable_right
  intro i
  cases i
  · exact measurable_const
  · exact (fiber _).squaredError_measurable

private theorem comparedExtendedError_measurable : Measurable comparedExtendedError := by
  apply measurable_from_prod_countable_right
  intro i
  cases i
  · exact measurable_const
  · exact (fiber _).squaredError_measurable

private theorem extended_agreement :
    actualExtendedError =ᵐ[extendedRetained] comparedExtendedError := by
  apply (ae_map_iff admittedEmbedding_measurable.aemeasurable
    (measurableSet_eq_fun actualExtendedError_measurable comparedExtendedError_measurable)).mpr
  exact ae_of_all _ (fun _ => rfl)

private theorem actualExtendedError_integrable : Integrable actualExtendedError chargedOriginal := by
  have retained : Integrable actualExtendedError extendedRetained := by
    apply (integrable_map_measure actualExtendedError_measurable.aestronglyMeasurable
      admittedEmbedding_measurable.aemeasurable).mpr
    exact error_integrable
  apply integrable_add_measure.mpr
  exact ⟨integrable_dirac (by simp),retained⟩

/-- A positive original endpoint atom with no admitted optical state remains
in the full denominator and contributes its direct squared-error charge nine. -/
theorem unadmitted_endpoint_charged_at_original_mass :
    extendedTime endpoint.1 = 2 ∧ chargedOriginal {endpoint} ≥ 1 ∧
    (∫ z, actualExtendedError z ∂(chargedOriginal-extendedRetained)) = 9 ∧
    (∫ z, actualExtendedError z ∂chargedOriginal) / chargedOriginal.real univ ≤
      ((620/9:ℝ)*fundamentalArea 1+9) / chargedOriginal.real univ := by
  have positive : 0 < chargedOriginal.real univ := by
    rw [chargedOriginal,measureReal_add_apply]
    simp only [Measure.real,Measure.dirac_apply_of_mem (mem_univ endpoint),ENNReal.toReal_one]
    positivity
  have included : extendedRetained ≤ chargedOriginal := Measure.le_add_left le_rfl
  have omitted : chargedOriginal-extendedRetained = Measure.dirac endpoint :=
    Measure.add_sub_cancel
  have charge : (∫ z, actualExtendedError z ∂(chargedOriginal-extendedRetained)) = 9 := by
    rw [omitted,integral_dirac]
    rfl
  have compared_bound : (∫ z, comparedExtendedError z ∂extendedRetained) ≤
      (620/9:ℝ)*fundamentalArea 1 := by
    rw [extendedRetained,integral_map admittedEmbedding_measurable.aemeasurable
      comparedExtendedError_measurable.aestronglyMeasurable]
    exact optical_bound
  refine ⟨rfl,?_,charge,?_⟩
  · simp [chargedOriginal]
  · exact original_normalized_with_charge_le chargedOriginal extendedRetained positive included
      actualExtendedError comparedExtendedError actualExtendedError_integrable extended_agreement
      _ 9 compared_bound charge.le

private def singularOriginal : Measure (Bool × Horizontal) :=
  Measure.dirac (false,aperture false) + labels.compProd conditional

private instance singularOriginal_finite : IsFiniteMeasure singularOriginal := by
  unfold singularOriginal
  infer_instance

/-- A spatial sensor atom at an admitted time receives its direct actual
point-error estimate. It is never passed to the area-density theorem. -/
theorem sensor_atom_separate_charge :
    (∫ z, error z ∂(singularOriginal-labels.compProd conditional)) = 1 ∧
    (∫ z, error z ∂singularOriginal) / singularOriginal.real univ ≤
      ((620/9:ℝ)*fundamentalArea 1+1) / singularOriginal.real univ := by
  have point : error (false,aperture false) = 1 := by
    simpa only [error,height,time,add_zero,one_pow] using center_error false
  have positive : 0 < singularOriginal.real univ := by
    rw [singularOriginal,measureReal_add_apply]
    simp only [Measure.real,Measure.dirac_apply_of_mem (mem_univ _),ENNReal.toReal_one]
    positivity
  have included : labels.compProd conditional ≤ singularOriginal := Measure.le_add_left le_rfl
  have omitted : singularOriginal-labels.compProd conditional =
      Measure.dirac (false,aperture false) := Measure.add_sub_cancel
  have charge : (∫ z, error z ∂(singularOriginal-labels.compProd conditional)) = 1 := by
    rw [omitted,integral_dirac]
    exact point
  have integrable : Integrable error singularOriginal :=
    integrable_add_measure.mpr ⟨integrable_dirac (by simp),error_integrable⟩
  refine ⟨charge,?_⟩
  exact original_normalized_with_charge_le singularOriginal (labels.compProd conditional)
    positive included error error integrable (ae_of_all _ (fun _ => rfl))
    _ 1 optical_bound charge.le

end
end Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.correlated_two_label_optical_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.correlated_two_label_optical_mixture

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.correlated_law_excludes_cross_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.correlated_law_excludes_cross_pair

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.partial_retention_original_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.partial_retention_original_denominator

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.unadmitted_endpoint_charged_at_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.unadmitted_endpoint_charged_at_original_mass

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.sensor_atom_separate_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveAcquisitionBridgeRegressions.sensor_atom_separate_charge
