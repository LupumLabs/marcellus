import Navier.Semantics.FreeSurfaceNormalStability
import Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions
import Navier.Semantics.FreeSurfaceVisibilityCoverageRegressions

/-! Exact geometry and response controls. They do not validate a renderer. -/

namespace Navier.Semantics.FreeSurfaceNormalStabilityRegressions

open Set Filter MeasureTheory TractionCapBoundary FreeSurfacePerspectiveCamera
  FreeSurfacePerspectiveLocalError FreeSurfaceNormalStability FreeSurfaceOpticalConeScene
  FreeSurfaceWeightedObservationMeasure FreeSurfaceVisibilityCoverage
open scoped NNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def axis : Horizontal := WithLp.toLp 2 (Pi.single 0 1)

theorem axis_norm : ‖axis‖ = 1 := by simp [axis,PiLp.norm_single]

theorem coordinate_gradient (X : Horizontal) : HasGradientAt (fun Y : Horizontal => Y 0) axis X := by
  have same : (fun Y : Horizontal => Y 0) = fun Y => inner ℝ axis Y := by
    funext Y
    simp [axis,PiLp.inner_apply]
  rw [same,hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ Horizontal axis).hasFDerivAt

def narrowGraph (ε : ℝ) (X : Horizontal) : ℝ := min (max (X 0) (-ε)) ε

theorem narrow_height {ε : ℝ} (positive : 0 < ε) (X : Horizontal) :
    |narrowGraph ε X| ≤ ε := by
  apply abs_le.mpr
  exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem narrow_gradient {ε : ℝ} (positive : 0 < ε) :
    HasGradientAt (narrowGraph ε) axis 0 := by
  apply (coordinate_gradient 0).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : Horizontal) positive] with X hX
  have hn : ‖X‖ < ε := by simpa using hX
  have hc := PiLp.norm_apply_le X 0
  rw [Real.norm_eq_abs] at hc
  have lower : -ε ≤ X 0 := by linarith [neg_le_abs (X 0)]
  have upper : X 0 ≤ ε := by linarith [le_abs_self (X 0)]
  simp only [narrowGraph,max_eq_left lower,min_eq_left upper]

theorem normal_axis_ne_flat : unitNormal axis ≠ unitNormal 0 := by
  intro same
  have coordinate := congrArg (fun v : Cartesian => v 0) same
  simp [unitNormal,normal,axis] at coordinate
  exact (jacobian_pos axis).ne' coordinate

/-- An arbitrarily small uniform height cap leaves the same nonzero normal gap. -/
theorem height_only_failure {ε : ℝ} (positive : 0 < ε) :
    (∀ X, |narrowGraph ε X| ≤ ε) ∧ HasGradientAt (narrowGraph ε) axis 0 ∧
      0 < ‖unitNormal axis-unitNormal 0‖ :=
  ⟨narrow_height positive,narrow_gradient positive,
    norm_pos_iff.mpr (sub_ne_zero.mpr normal_axis_ne_flat)⟩

theorem same_hit_slope_bound : ‖unitNormal axis-unitNormal 0‖ ≤ 1 := by
  simpa only [sub_zero,axis_norm] using unitNormal_sub_le axis 0

theorem narrow_lipschitz (ε : ℝ) : LipschitzWith 1 (narrowGraph ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have first : |narrowGraph ε X-narrowGraph ε Y| ≤
      |max (X 0) (-ε)-max (Y 0) (-ε)| := by
    simpa [narrowGraph] using abs_min_sub_min_le_max (max (X 0) (-ε)) ε (max (Y 0) (-ε)) ε
  have second := abs_max_sub_max_le_abs (X 0) (Y 0) (-ε)
  have coordinate := PiLp.norm_apply_le (X-Y) 0
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at coordinate
  rw [Real.dist_eq,dist_eq_norm]
  simpa only [NNReal.coe_one,one_mul] using first.trans (second.trans coordinate)

def verticalCamera : Camera := ⟨0,0,4,by norm_num⟩

def narrowAdmission {ε : ℝ} (positive : 0 < ε) (below : ε < 4) :
    GraphAdmission verticalCamera (narrowGraph ε) 1 (-ε) ε 0 where
  lipschitz := narrow_lipschitz ε
  lower_le_upper := by linarith
  lower_bound := fun X => (abs_le.mp (narrow_height positive X)).1
  upper_bound := fun X => (abs_le.mp (narrow_height positive X)).2
  below_camera := below
  a0_nonneg := le_rfl
  perspective_bound := by norm_num [verticalCamera]
  contraction := by norm_num

def verticalFlatAdmission : GraphAdmission verticalCamera (fun _ => 0) 0 0 0 0 where
  lipschitz := LipschitzWith.const 0
  lower_le_upper := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num [verticalCamera]
  a0_nonneg := le_rfl
  perspective_bound := by norm_num [verticalCamera]
  contraction := by norm_num

/-- Equal primary hits do not identify the two physical slopes. -/
theorem same_hit_physical_slopes {ε : ℝ} (positive : 0 < ε) (below : ε < 4) :
    horizontal (primaryPoint (narrowAdmission positive below)) =
      horizontal (primaryPoint verticalFlatAdmission) ∧
    HasGradientAt (narrowGraph ε) axis (horizontal (primaryPoint (narrowAdmission positive below))) ∧
    HasGradientAt (fun _ : Horizontal => (0:ℝ)) 0 (horizontal (primaryPoint verticalFlatAdmission)) ∧
    0 < ‖unitNormal axis-unitNormal 0‖ ∧ ‖unitNormal axis-unitNormal 0‖ ≤ 1 := by
  have narrowHit : horizontal (primaryPoint (narrowAdmission positive below)) = 0 := by
    simp [primaryPoint,horizontal_lift,rayHorizontal,raySlope,verticalCamera]
  have flatHit : horizontal (primaryPoint verticalFlatAdmission) = 0 := by
    simp [primaryPoint,horizontal_lift,rayHorizontal,raySlope,verticalCamera]
  refine ⟨narrowHit.trans flatHit.symm,?_,hasGradientAt_const _ _,
    (height_only_failure positive).2.2,same_hit_slope_bound⟩
  simpa only [narrowHit] using narrow_gradient positive

def obliqueCamera : Camera := ⟨0,-axis,4,by norm_num⟩

def clippedCoordinate (X : Horizontal) : ℝ := min (max (X 0) (-1)) 1

def curvedGraph (X : Horizontal) : ℝ := 31/64+(clippedCoordinate X)^2

def curvedGradient (X : Horizontal) : Horizontal := (2*X 0) • axis

theorem clipped_bounds (X : Horizontal) : -1 ≤ clippedCoordinate X ∧ clippedCoordinate X ≤ 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem clipped_lipschitz : LipschitzWith 1 clippedCoordinate := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have first := abs_min_sub_min_le_max (max (X 0) (-1)) 1 (max (Y 0) (-1)) 1
  have second := abs_max_sub_max_le_abs (X 0) (Y 0) (-1)
  have coordinate := PiLp.norm_apply_le (X-Y) 0
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at coordinate
  have first' : |clippedCoordinate X-clippedCoordinate Y| ≤
      |max (X 0) (-1)-max (Y 0) (-1)| := by simpa [clippedCoordinate] using first
  rw [Real.dist_eq,dist_eq_norm]
  simpa only [NNReal.coe_one,one_mul] using first'.trans (second.trans coordinate)

theorem curved_lipschitz : LipschitzWith 2 curvedGraph := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have x := clipped_bounds X
  have y := clipped_bounds Y
  have clip := clipped_lipschitz.dist_le_mul X Y
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at clip
  have sum : |clippedCoordinate X+clippedCoordinate Y| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have factor : |curvedGraph X-curvedGraph Y| =
      |clippedCoordinate X-clippedCoordinate Y| * |clippedCoordinate X+clippedCoordinate Y| := by
    rw [← abs_mul]
    congr 1
    unfold curvedGraph
    ring
  rw [Real.dist_eq,dist_eq_norm,factor]
  norm_num only [NNReal.coe_ofNat] at clip ⊢
  calc
    _ ≤ |clippedCoordinate X-clippedCoordinate Y| * 2 :=
      mul_le_mul_of_nonneg_left sum (abs_nonneg _)
    _ ≤ ‖X-Y‖*2 := mul_le_mul_of_nonneg_right clip (by norm_num)
    _ = _ := by ring

theorem curved_gradient_lipschitz : LipschitzWith 2 curvedGradient := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have coordinate := PiLp.norm_apply_le (X-Y) 0
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at coordinate
  rw [dist_eq_norm,dist_eq_norm]
  have expression : curvedGradient X-curvedGradient Y = (2*(X 0-Y 0)) • axis := by
    unfold curvedGradient
    module
  rw [expression,norm_smul,axis_norm]
  norm_num only [Real.norm_eq_abs,abs_mul,mul_one,NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_left coordinate (by norm_num : (0:ℝ) ≤ 2)

theorem curved_gradient {X : Horizontal} (inside : -1 < X 0 ∧ X 0 < 1) :
    HasGradientAt curvedGraph (curvedGradient X) X := by
  have polynomial : HasGradientAt (fun Y : Horizontal => 31/64+(Y 0)^2) (curvedGradient X) X := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! ((coordinate_gradient X).hasFDerivAt.pow 2).const_add (31/64) using 1
    ext Y
    simp [curvedGradient,InnerProductSpace.toDual_apply_apply,axis,PiLp.inner_apply]
  apply polynomial.congr_of_eventuallyEq
  have low : {Y : Horizontal | -1 < Y 0} ∈ 𝓝 X :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).mem_nhds inside.1
  have high : {Y : Horizontal | Y 0 < 1} ∈ 𝓝 X :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0) continuous_const).mem_nhds inside.2
  filter_upwards [low,high] with Y hl hu
  simp only [curvedGraph,clippedCoordinate,max_eq_left hl.le,min_eq_left hu.le]

def flatAdmission : GraphAdmission obliqueCamera (fun _ => 0) 0 0 0 (1/4) where
  lipschitz := LipschitzWith.const 0
  lower_le_upper := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num [obliqueCamera]
  a0_nonneg := by norm_num
  perspective_bound := by norm_num [obliqueCamera,axis_norm]
  contraction := by norm_num

def curvedAdmission : GraphAdmission obliqueCamera curvedGraph 2 (31/64) (95/64) (1/4) where
  lipschitz := curved_lipschitz
  lower_le_upper := by norm_num
  lower_bound := fun X => by unfold curvedGraph; nlinarith [sq_nonneg (clippedCoordinate X)]
  upper_bound := fun X => by
    have bounds := clipped_bounds X
    unfold curvedGraph
    nlinarith [sq_nonneg (clippedCoordinate X-1),sq_nonneg (clippedCoordinate X+1)]
  below_camera := by norm_num [obliqueCamera]
  a0_nonneg := by norm_num
  perspective_bound := by norm_num [obliqueCamera,axis_norm]
  contraction := by norm_num

theorem oblique_ray (z : ℝ) : rayHorizontal obliqueCamera z = (-z/4) • axis := by
  simp only [rayHorizontal,raySlope,obliqueCamera,zero_sub,neg_neg]
  module

theorem flat_height : primaryHeight flatAdmission = 0 :=
  (residual_strictMono flatAdmission).injective ((primaryHeight_spec flatAdmission).2.trans
    (by simp [FreeSurfacePerspectiveCamera.residual]))

theorem curved_height : primaryHeight curvedAdmission = 1/2 := by
  apply (residual_strictMono curvedAdmission).injective
  rw [(primaryHeight_spec curvedAdmission).2]
  norm_num [FreeSurfacePerspectiveCamera.residual,curvedGraph,clippedCoordinate,oblique_ray,axis]

theorem flat_hit : horizontal (primaryPoint flatAdmission) = 0 := by
  simp only [primaryPoint,horizontal_lift,flat_height,oblique_ray,neg_zero,zero_div,zero_smul]

theorem curved_hit : horizontal (primaryPoint curvedAdmission) = (-1/8 : ℝ) • axis := by
  rw [primaryPoint,horizontal_lift,curved_height,oblique_ray]
  norm_num

theorem oblique_physical_gradients :
    HasGradientAt (fun _ : Horizontal => (0:ℝ)) 0 (horizontal (primaryPoint flatAdmission)) ∧
    HasGradientAt curvedGraph (curvedGradient (horizontal (primaryPoint curvedAdmission)))
      (horizontal (primaryPoint curvedAdmission)) := by
  refine ⟨hasGradientAt_const _ _,curved_gradient ?_⟩
  norm_num [curved_hit,axis]

/-- Same-point slopes agree, but the physical normals at the distinct hits do not. -/
theorem oblique_displaced_normal :
    curvedGradient (horizontal (primaryPoint flatAdmission)) = 0 ∧
    0 < ‖unitNormal 0-unitNormal (curvedGradient (horizontal (primaryPoint curvedAdmission)))‖ ∧
    ‖unitNormal 0-unitNormal (curvedGradient (horizontal (primaryPoint curvedAdmission)))‖ ≤ 31/64 := by
  have slope : curvedGradient (horizontal (primaryPoint flatAdmission)) = 0 := by
    rw [flat_hit]
    simp [curvedGradient]
  have height : |(0:ℝ)-curvedGraph (horizontal (primaryPoint flatAdmission))| ≤ 31/64 := by
    norm_num [flat_hit,curvedGraph,clippedCoordinate]
  have bounded := normal_at_actual_bound (h := 31/64) (p := 0)
    flatAdmission curvedAdmission (fun _ => 0) curvedGradient
    curved_gradient_lipschitz height (by rw [slope]; simp)
  have different : unitNormal 0 ≠ unitNormal (curvedGradient (horizontal (primaryPoint curvedAdmission))) := by
    intro equal
    have coordinate := congrArg (fun v : Cartesian => v 0) equal
    have positive := jacobian_pos (curvedGradient (horizontal (primaryPoint curvedAdmission)))
    norm_num [curved_hit,curvedGradient,unitNormal,normal,axis] at coordinate positive
    exact positive.ne' coordinate
  refine ⟨slope,norm_pos_iff.mpr (sub_ne_zero.mpr different),?_⟩
  norm_num [normalAllowance] at bounded
  exact bounded

theorem identical_graphs {c : Camera} {η : Horizontal → ℝ} {P : ℝ≥0}
    {lower upper a : ℝ} (g : GraphAdmission c η P lower upper a)
    (gradient : Horizontal → Horizontal) {H : ℝ≥0} (regular : LipschitzWith H gradient) :
    ‖unitNormal (gradient (horizontal (primaryPoint g)))-
      unitNormal (gradient (horizontal (primaryPoint g)))‖ ≤ normalAllowance a P 0 0 H := by
  exact normal_at_actual_bound g g gradient gradient regular
    (by simp) (by simp)

theorem normal_cap (a h p : ℝ) (P H : ℝ≥0) : normalAllowance a P h p H ≤ 2 :=
  min_le_left _ _

theorem grazing_margin_refused {c : Camera} {η : Horizontal → ℝ} {P : ℝ≥0}
    {lower upper a : ℝ} (g : GraphAdmission c η P lower upper a)
    (grazing : 1 ≤ a*(P:ℝ)) : False := by
  linarith [g.contraction]

theorem local_normal_does_not_certify_visibility :
    HasGradientAt FreeSurfaceOpticalConeSceneRegressions.bump 0 0 ∧
    onGraph FreeSurfaceOpticalConeSceneRegressions.bump
      (outgoing (lift 0 0) (reflected FreeSurfaceOpticalConeSceneRegressions.remoteCamera 0)
        (2*Real.sqrt 2)) :=
  ⟨FreeSurfaceOpticalConeSceneRegressions.bump_gradient_at_launch,
    FreeSurfaceOpticalConeSceneRegressions.remote_rehit_without_margin.2.1⟩

theorem response_cap (pair : ReflectionComparison) (law : ReflectionLaw) :
    |pair.first law-pair.second law| ≤ law.range :=
  (pair.discrepancy law).trans (min_le_left _ _)

def flatComparison : ReflectionComparison where
  camera := FreeSurfaceOpticalConeSceneRegressions.camera
  actual := FreeSurfaceOpticalConeSceneRegressions.flat
  candidate := FreeSurfaceOpticalConeSceneRegressions.flat
  actualGradient := fun _ => 0
  candidateGradient := fun _ => 0
  actualSlope := 0
  candidateSlope := 0
  actualLower := 0
  actualUpper := 0
  actualPerspective := 1/4
  candidateLower := 0
  candidateUpper := 0
  candidatePerspective := 1/4
  actualAdmission := FreeSurfaceOpticalConeSceneRegressions.flat_admission
  candidateAdmission := FreeSurfaceOpticalConeSceneRegressions.flat_admission
  emitter := FreeSurfaceOpticalConeSceneRegressions.patch
  actualScene := FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds
  candidateScene := FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds
  actual_gradient := hasGradientAt_const _ _
  candidate_gradient := hasGradientAt_const _ _
  gradientGain := 0
  candidate_regular := LipschitzWith.const 0
  heightError := 0
  slopeError := 0
  height_bound := by simp
  slope_bound := by simp

/-- A declared constant scalar reflection law, not a calibrated water model. -/
def constantLaw : ReflectionLaw where
  fresnel := fun _ => 1
  illumination := fun _ _ => 1/2
  range := 1
  fresnelGain := 0
  positionGain := 0
  directionGain := 0
  fresnel_range := fun _ => by norm_num
  fresnel_lipschitz := LipschitzWith.const 1
  illumination_range := fun _ _ => by norm_num
  illumination_difference := fun _ _ _ _ => by norm_num

theorem complete_flat_response : flatComparison.first constantLaw = 1/2 ∧
    flatComparison.second constantLaw = 1/2 ∧ flatComparison.allowance constantLaw = 0 ∧
    CompleteBranch flatComparison.actualAdmission flatComparison.emitter 0 ∧
    CompleteBranch flatComparison.candidateAdmission flatComparison.emitter 0 := by
  have branches := flatComparison.complete_branches
  refine ⟨?_,?_,?_,branches.1,branches.2⟩
  · norm_num [ReflectionComparison.first,directReflection,constantLaw]
  · norm_num [ReflectionComparison.second,directReflection,constantLaw]
  · norm_num [ReflectionComparison.allowance,constantLaw,normalGain,flatComparison,normalAllowance,pointAllowance]

local instance : MeasurableSpace Bool := ⊤

def oneRetainedAtom : Observation Bool 0 0 :=
  { FreeSurfaceVisibilityCoverageRegressions.repeatedLabels with
    retained := Measure.dirac true
    le_original := by
      change Measure.dirac true ≤ Measure.dirac false+Measure.dirac true
      calc
        _ = 0+Measure.dirac true := (zero_add _).symm
        _ ≤ Measure.dirac false+Measure.dirac true := add_le_add bot_le le_rfl }

def atomicFirst (z : Bool) : ℝ := if z then 1/2 else 1
def atomicSecond (z : Bool) : ℝ := if z then 1/2 else 0

/-- The uncertified atom carries half the original mass, at the same shutter time. -/
theorem atomic_reflection_charge : oneRetainedAtom.time false = oneRetainedAtom.time true ∧
    oneRetainedAtom.mass = 2 ∧ oneRetainedAtom.omitted.real univ = 1 ∧
    |output oneRetainedAtom atomicSecond-output oneRetainedAtom atomicFirst| = 1/2 ∧
    |output oneRetainedAtom atomicSecond-output oneRetainedAtom atomicFirst| ≤ 1/2 := by
  have mass : oneRetainedAtom.mass = 2 := FreeSurfaceVisibilityCoverageRegressions.repeated_labels_mass
  have omitted : oneRetainedAtom.omitted.real univ = 1 := by
    rw [Observation.omitted_mass,mass]
    norm_num [oneRetainedAtom,measureReal_def]
  have firstIntegrable : Integrable atomicFirst oneRetainedAtom.original := by
    apply integrable_of_range (lower := 0) (upper := 1)
    · exact (measurable_of_countable atomicFirst).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => by cases z <;> norm_num [atomicFirst])
  have secondIntegrable : Integrable atomicSecond oneRetainedAtom.original := by
    apply integrable_of_range (lower := 0) (upper := 1)
    · exact (measurable_of_countable atomicSecond).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => by cases z <;> norm_num [atomicSecond])
  have bound := direct_reflection_output_bound oneRetainedAtom constantLaw (fun _ => flatComparison)
    atomicFirst atomicSecond firstIntegrable secondIntegrable
    (Eventually.of_forall (fun z => by cases z <;> norm_num [atomicFirst,constantLaw]))
    (Eventually.of_forall (fun z => by cases z <;> norm_num [atomicSecond,constantLaw]))
    (by simp [oneRetainedAtom,atomicFirst,complete_flat_response.1])
    (by simp [oneRetainedAtom,atomicSecond,complete_flat_response.2.1])
    (by simpa only [complete_flat_response.2.2.1] using
      (integrable_const (0:ℝ) : Integrable (fun _ : Bool => (0:ℝ)) oneRetainedAtom.retained))
    (common := 0) (by simp only [complete_flat_response.2.2.1,integral_zero,le_refl])
    (charged := 1) omitted.le
  have exactGap : |output oneRetainedAtom atomicSecond-output oneRetainedAtom atomicFirst| = 1/2 := by
    change |output FreeSurfaceVisibilityCoverageRegressions.repeatedLabels atomicSecond-
      output FreeSurfaceVisibilityCoverageRegressions.repeatedLabels atomicFirst| = 1/2
    rw [FreeSurfaceVisibilityCoverageRegressions.repeated_labels_output,
      FreeSurfaceVisibilityCoverageRegressions.repeated_labels_output]
    norm_num [atomicFirst,atomicSecond]
  exact ⟨rfl,mass,omitted,exactGap,by simpa only [mass,constantLaw,NNReal.coe_one,one_mul,zero_add] using bound⟩

end
end Navier.Semantics.FreeSurfaceNormalStabilityRegressions
