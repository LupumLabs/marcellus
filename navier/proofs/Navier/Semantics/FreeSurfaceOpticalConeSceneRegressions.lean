import Navier.Semantics.FreeSurfaceOpticalConeScene

namespace Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions

open Set TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfaceOpticalConeScene
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def camera : Camera := ⟨WithLp.toLp 2 ![1,0],0,4,by norm_num⟩
def flat : Horizontal → ℝ := fun _ => 0

theorem flat_admission : GraphAdmission camera flat 0 0 0 (1/4) := by
  constructor
  · exact LipschitzWith.const 0
  · exact le_rfl
  · intro X; exact le_rfl
  · intro X; exact le_rfl
  · norm_num [camera]
  · norm_num
  · norm_num [camera,PiLp.norm_eq_of_L2,Fin.sum_univ_succ]
  · norm_num

theorem camera_nonzero_perspective : ‖camera.sensor-camera.aperture‖/camera.height = 1/4 := by
  norm_num [camera,PiLp.norm_eq_of_L2,Fin.sum_univ_succ]

theorem flat_primary_height : primaryHeight flat_admission = 0 := by
  apply (residual_strictMono flat_admission).injective
  exact (primaryHeight_spec flat_admission).2.trans (by simp [FreeSurfacePerspectiveCamera.residual,flat])

theorem flat_primary_point : primaryPoint flat_admission = lift (WithLp.toLp 2 ![1,0]) 0 := by
  unfold primaryPoint
  rw [flat_primary_height]
  simp [rayHorizontal,camera]

private theorem camera_slope : raySlope camera = WithLp.toLp 2 ![1/4,0] := by
  ext i
  fin_cases i <;> norm_num [raySlope,camera]

private theorem camera_slope_norm : ‖raySlope camera‖ = (1:ℝ)/4 := by
  rw [raySlope_norm,camera_nonzero_perspective]

private theorem jacobian_bounds : 1 ≤ jacobian (raySlope camera) ∧
    jacobian (raySlope camera) ≤ (17:ℝ)/16 := by
  constructor
  · exact one_le_radiusJacobian _
  · change radiusJacobian ‖raySlope camera‖ ≤ _
    rw [camera_slope_norm]
    have hs := radiusJacobian_sq ((1:ℝ)/4)
    have hn := radiusJacobian_nonneg ((1:ℝ)/4)
    nlinarith

private theorem vertical_bound : (15:ℝ)/17 ≤ verticalLower 0 (1/4) := by
  have positive := jacobian_pos (raySlope camera)
  have bound := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ) by norm_num) positive jacobian_bounds.2
  have j : jacobian (raySlope camera) = radiusJacobian (1/4) := by
    unfold jacobian
    rw [camera_slope_norm]
  rw [j] at bound
  norm_num at bound
  norm_num [verticalLower]
  linarith

def patch : Emitter := ⟨WithLp.toLp 2 ![9/10,-1/10],WithLp.toLp 2 ![8/5,1/10],2,.downward⟩

private theorem horizon_bound : horizon 0 0 (1/4) patch ≤ (34:ℝ)/15 := by
  have positive : 0 < verticalLower 0 (1/4) := by linarith [vertical_bound]
  unfold horizon
  simp only [patch,sub_zero,NNReal.coe_zero]
  apply (div_le_iff₀ positive).mpr
  linarith [vertical_bound]

private theorem direction_zero : 0 ≤ directionUpper camera 0 (1/4) 0 ∧
    directionUpper camera 0 (1/4) 0 ≤ (1:ℝ)/4 ∧
    directionLower camera 0 (1/4) 0 = directionUpper camera 0 (1/4) 0 := by
  have ji : (jacobian (raySlope camera))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ jacobian_bounds.1
  have jp := inv_nonneg.mpr (jacobian_pos (raySlope camera)).le
  have coord : raySlope camera 0 = (1:ℝ)/4 := by rw [camera_slope]; rfl
  refine ⟨?_,?_,?_⟩
  · norm_num only [directionUpper,coneCorrection,NNReal.coe_zero,zero_mul,mul_zero,add_zero]
    rw [coord]
    positivity
  · norm_num only [directionUpper,coneCorrection,NNReal.coe_zero,zero_mul,mul_zero,add_zero]
    rw [coord]
    linarith
  · simp [directionLower,directionUpper,coneCorrection]

theorem finite_patch_bounds : SceneBounds camera 0 0 0 (1/4) patch := by
  have vp : 0 < verticalLower 0 (1/4) := by linarith [vertical_bound]
  have sp : 0 ≤ horizon 0 0 (1/4) patch := by
    unfold horizon
    exact div_nonneg (by norm_num [patch]) vp.le
  constructor
  · norm_num [patch]
  · rfl
  · simpa using vp
  · right
    refine ⟨0,Or.inl ?_⟩
    norm_num [rayHorizontal,raySlope,camera,patch]
  · intro i
    simp only [rayHorizontal,zero_smul,sub_zero,min_self,max_self]
    fin_cases i
    · change (9/10:ℝ) ≤ 1+horizon 0 0 (1/4) patch * min 0 (directionLower camera 0 (1/4) 0) ∧
        1+horizon 0 0 (1/4) patch * max 0 (directionUpper camera 0 (1/4) 0) ≤ 8/5
      have low := direction_zero.1
      have high := direction_zero.2.1
      have same := direction_zero.2.2
      rw [same,min_eq_left low,max_eq_right low]
      have mul := mul_le_mul horizon_bound high low (by norm_num : (0:ℝ) ≤ 34/15)
      constructor <;> linarith
    · have dl : directionLower camera 0 (1/4) 1 = 0 := by
        simp only [directionLower,coneCorrection,NNReal.coe_zero,zero_mul,mul_zero,sub_zero]
        rw [camera_slope]
        norm_num
      have du : directionUpper camera 0 (1/4) 1 = 0 := by
        simp only [directionUpper,coneCorrection,NNReal.coe_zero,zero_mul,mul_zero,add_zero]
        rw [camera_slope]
        norm_num
      change (-1/10:ℝ) ≤ 0+horizon 0 0 (1/4) patch * min 0 (directionLower camera 0 (1/4) 1) ∧
        0+horizon 0 0 (1/4) patch * max 0 (directionUpper camera 0 (1/4) 1) ≤ 1/10
      rw [dl,du]
      norm_num

/-- Nonzero perspective, finite patch, and a plane between camera and graph. -/
theorem perspective_complete_branch : CompleteBranch flat_admission patch 0 := by
  exact complete_branch_of_admissions flat_admission finite_patch_bounds 0
    (hasGradientAt_const (𝕜 := ℝ) (F := Horizontal) (c := 0) (x := _))

theorem emitter_strictly_between : (0:ℝ) < patch.height ∧ patch.height < camera.height := by
  norm_num [patch,camera]

theorem incoming_patch_miss : ¬ inRectangle patch (rayHorizontal camera patch.height) := by
  intro h
  have hh := (h 0).1
  norm_num [patch,rayHorizontal,raySlope,camera] at hh

/-- Enlarging the physical patch makes its incoming intersection a real event. -/
def interceptingPatch : Emitter := { patch with lower := WithLp.toLp 2 ![2/5,-1/10] }

theorem incoming_patch_interception : onEmitter interceptingPatch (incoming camera (1/2)) ∧
    (1/2:ℝ) ∈ Ioo 0 (primaryParameter flat_admission) := by
  constructor
  · constructor
    · norm_num [onEmitter,incoming,camera,interceptingPatch,patch,lift]
      rfl
    · intro i
      fin_cases i <;> norm_num [incoming,camera,interceptingPatch,patch,lift,inRectangle,horizontal]
  · unfold primaryParameter
    rw [flat_primary_height]
    norm_num [camera]

theorem closed_support_edge : inRectangle patch patch.lower := by
  intro i
  fin_cases i <;> norm_num [patch]

theorem upward_orientation_refused : ¬ frontFacing {patch with orientation := .upward}
    (reflected camera 0) := by
  have rp := reflected_vertical_pos flat_admission finite_patch_bounds 0 (by simp)
  simpa only [frontFacing,not_lt] using rp.le

theorem strict_margin_equality_refused {rz P rh : ℝ} (equal : rz-P*rh=0) : ¬ 0 < rz-P*rh := by
  rw [equal]
  exact lt_irrefl 0

theorem exact_launch_root : outgoing (primaryPoint flat_admission) (reflected camera 0) 0 =
    primaryPoint flat_admission ∧ onGraph flat (primaryPoint flat_admission) :=
  ⟨outgoing_zero _ _,primary_onGraph flat_admission⟩

/-- Closed emitter at the camera start is a touching event, not a clear ray. -/
def touchingPatch : Emitter := { patch with lower := WithLp.toLp 2 ![-1/10,-1/10], height := 4 }

theorem touching_camera_start_refused : onEmitter touchingPatch (incoming camera 0) ∧
    ¬ SceneBounds camera 0 0 0 (1/4) touchingPatch := by
  have hit : onEmitter touchingPatch (incoming camera 0) := by
    constructor
    · norm_num [incoming,camera,touchingPatch,patch,lift]
      rfl
    · intro i
      fin_cases i <;> norm_num [incoming,camera,touchingPatch,patch,lift,horizontal]
  refine ⟨hit,?_⟩
  intro bounds
  exact incoming_emitter_excluded flat_admission bounds (le_refl 0) hit

/-- A bounded globally Lipschitz graph, flat near launch and rising remotely. -/
def bump (X : Horizontal) : ℝ := 2*min (max (X 0-1) 0) 1

theorem bump_lipschitz : LipschitzWith 2 bump := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have hm0 := abs_min_sub_min_le_max (max (X 0-1) 0) 1 (max (Y 0-1) 0) 1
  have hm : |min (max (X 0-1) 0) 1-min (max (Y 0-1) 0) 1| ≤
      |max (X 0-1) 0-max (Y 0-1) 0| := by simpa using hm0
  have hx := abs_max_sub_max_le_abs (X 0-1) (Y 0-1) 0
  have shift : |X 0-1-(Y 0-1)|=|X 0-Y 0| := by congr 1; ring
  rw [shift] at hx
  have hc := PiLp.norm_apply_le (X-Y) 0
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at hc
  rw [Real.dist_eq,dist_eq_norm]
  unfold bump
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num only [NNReal.coe_ofNat]
  nlinarith

theorem bump_height_bounds (X : Horizontal) : 0 ≤ bump X ∧ bump X ≤ 2 := by
  have h0 : 0 ≤ min (max (X 0-1) 0) 1 := le_min (le_max_right _ _) (by norm_num)
  have h1 : min (max (X 0-1) 0) 1 ≤ 1 := min_le_right _ _
  unfold bump
  constructor <;> linarith

theorem bump_gradient_at_launch : HasGradientAt bump 0 0 := by
  apply (hasGradientAt_const (𝕜 := ℝ) (F := Horizontal) (c := 0) (x := 0)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : Horizontal) (by norm_num : (0:ℝ)<1)] with X hX
  have hc := PiLp.norm_apply_le X 0
  rw [Real.norm_eq_abs] at hc
  have hnorm : ‖X‖ < 1 := by simpa using hX
  have xx : X 0 ≤ 1 := by nlinarith [le_abs_self (X 0)]
  simp [bump,max_eq_right (by linarith : X 0-1 ≤ 0)]

def remoteCamera : Camera := ⟨0,WithLp.toLp 2 ![-4,0],4,by norm_num⟩

private theorem remote_direction : reflected remoteCamera 0 =
    (Real.sqrt 2)⁻¹ • lift (WithLp.toLp 2 ![1,0]) 1 := by
  have slope : raySlope remoteCamera = WithLp.toLp 2 ![1,0] := by
    ext i
    fin_cases i <;> norm_num [raySlope,remoteCamera]
  have hn : ‖raySlope remoteCamera‖=1 := by
    rw [slope]
    norm_num [PiLp.norm_eq_of_L2,Fin.sum_univ_succ]
  have ja : jacobian (raySlope remoteCamera)=Real.sqrt 2 := by norm_num [jacobian,hn,radiusJacobian]
  have hp : jacobian (0:Horizontal)=1 := by norm_num [jacobian,radiusJacobian]
  have coeff : reflectionCoefficient remoteCamera 0 = 2/(Real.sqrt 2) := by
    simp [reflectionCoefficient,ja,hp]
  have hh := reflection_horizontal remoteCamera 0
  have hv := reflection_vertical remoteCamera 0
  rw [ja,coeff,slope] at hh
  rw [ja,coeff] at hv
  ext i
  fin_cases i
  · have h := congrArg (fun X : Horizontal => X 0) hh
    simpa [horizontal,lift] using h
  · have h := congrArg (fun X : Horizontal => X 1) hh
    simpa [horizontal,lift] using h
  · simpa [lift,div_eq_mul_inv,two_mul] using hv

/-- Exact departure at launch does not exclude a remote graph hit without a cone margin. -/
theorem remote_rehit_without_margin :
    onGraph bump (lift 0 0) ∧
    onGraph bump (outgoing (lift 0 0) (reflected remoteCamera 0) (2*Real.sqrt 2)) ∧
    0 < (reflected remoteCamera 0) 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have point : outgoing (lift 0 0) (reflected remoteCamera 0) (2*Real.sqrt 2) =
      lift (WithLp.toLp 2 ![2,0]) 2 := by
    rw [remote_direction]
    ext i
    fin_cases i <;> simp [outgoing,lift,hs]
  refine ⟨?_,?_,?_⟩
  · norm_num [onGraph,horizontal,lift,bump]
    rfl
  · rw [point]
    norm_num [onGraph,horizontal,lift,bump]
    rfl
  · rw [remote_direction]
    simp [lift]

theorem remote_primary_first {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ¬ onGraph bump (incoming remoteCamera t) := by
  have side : -4+t*4-1 ≤ (0:ℝ) := by linarith [ht.2]
  intro hit
  norm_num [onGraph,incoming,remoteCamera,horizontal,lift,bump] at hit
  rw [max_eq_right side] at hit
  norm_num at hit
  change 4*(1-t)=0 at hit
  linarith [ht.2]

theorem remote_margin_missing :
    ¬ 0 < reflected remoteCamera 0 2 - 2*‖horizontal (reflected remoteCamera 0)‖ := by
  rw [remote_direction]
  have hn : ‖(WithLp.toLp 2 ![1,0] : Horizontal)‖=1 := by
    norm_num [PiLp.norm_eq_of_L2,Fin.sum_univ_succ]
  have hh : horizontal ((Real.sqrt 2)⁻¹ • lift (WithLp.toLp 2 ![1,0]) 1) =
      (Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![1,0] : Horizontal) := by
    ext i
    fin_cases i <;> simp [horizontal,lift]
  have vv : ((Real.sqrt 2)⁻¹ • lift (WithLp.toLp 2 ![1,0]) 1 : Cartesian) 2 = (Real.sqrt 2)⁻¹ := by
    change (Real.sqrt 2)⁻¹ * lift (WithLp.toLp 2 ![1,0]) 1 2 = _
    rw [lift_vertical,mul_one]
  have h : 0 < (Real.sqrt 2)⁻¹ := by positivity
  rw [vv,hh,norm_smul,hn,Real.norm_eq_abs,abs_of_pos h]
  nlinarith

/-- Equality of the computed sufficient margin is refused, even for flat graphs. -/
theorem computed_margin_equality_refused :
    ¬ 0 < verticalLower 0 (Real.sqrt 3)-0*horizontalUpper 0 (Real.sqrt 3) := by
  norm_num [verticalLower,horizontalUpper,coneCorrection,radiusJacobian,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end
end Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions

/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_admission
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera_nonzero_perspective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.camera_nonzero_perspective
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_height
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.flat_primary_point
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.patch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.finite_patch_bounds
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.perspective_complete_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.perspective_complete_branch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.emitter_strictly_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.emitter_strictly_between
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_miss
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.interceptingPatch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_interception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.incoming_patch_interception
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.closed_support_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.closed_support_edge
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.upward_orientation_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.upward_orientation_refused
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.strict_margin_equality_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.strict_margin_equality_refused
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.exact_launch_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.exact_launch_root
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touchingPatch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touching_camera_start_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.touching_camera_start_refused
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_lipschitz
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_height_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_height_bounds
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_gradient_at_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.bump_gradient_at_launch
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remoteCamera
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_rehit_without_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_rehit_without_margin
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_primary_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_primary_first
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_margin_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.remote_margin_missing
/-- info: 'Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.computed_margin_equality_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalConeSceneRegressions.computed_margin_equality_refused
