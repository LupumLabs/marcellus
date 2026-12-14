import Navier.Semantics.FreeSurfacePerspectiveLocalError

/-! Local discrepancies are evaluated at the named graph's own primary hit.
The examples use nonzero perspective and bounded Lipschitz graphs. -/

namespace Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions

open Set TractionCapBoundary FreeSurfacePerspectiveCamera FreeSurfacePerspectiveLocalError
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def axis : Horizontal := WithLp.toLp 2 (Pi.single 0 1)
private def camera : Camera := ⟨0,-axis,4,by norm_num⟩
private def clipped (offset : ℝ) (X : Horizontal) : ℝ := min (max (X 0+offset) 0) 1

private theorem axis_norm : ‖axis‖ = 1 := by simp [axis,PiLp.norm_single]

private theorem clipped_lipschitz (offset : ℝ) : LipschitzWith 1 (clipped offset) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have hm0 := abs_min_sub_min_le_max (max (X 0+offset) 0) 1 (max (Y 0+offset) 0) 1
  have hm : |min (max (X 0+offset) 0) 1-min (max (Y 0+offset) 0) 1| ≤
      |max (X 0+offset) 0-max (Y 0+offset) 0| := by simpa using hm0
  have hx := abs_max_sub_max_le_abs (X 0+offset) (Y 0+offset) 0
  have shifted : |X 0+offset-(Y 0+offset)| = |X 0-Y 0| := by congr 1; ring
  rw [shifted] at hx
  have coordinate := PiLp.norm_apply_le (X-Y) 0
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at coordinate
  rw [Real.dist_eq,dist_eq_norm]
  simpa only [clipped,NNReal.coe_one,one_mul] using hm.trans (hx.trans coordinate)

private theorem clipped_bounds (offset : ℝ) (X : Horizontal) :
    0 ≤ clipped offset X ∧ clipped offset X ≤ 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

private def flatZero : GraphAdmission camera (fun _ => 0) 0 0 0 (1/4) where
  lipschitz := LipschitzWith.const 0
  lower_le_upper := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num [camera]
  a0_nonneg := by norm_num
  perspective_bound := by norm_num [camera,axis_norm]
  contraction := by norm_num

private def flatOne : GraphAdmission camera (fun _ => 1) 0 1 1 (1/4) where
  lipschitz := LipschitzWith.const 1
  lower_le_upper := le_rfl
  lower_bound := fun _ => le_rfl
  upper_bound := fun _ => le_rfl
  below_camera := by norm_num [camera]
  a0_nonneg := by norm_num
  perspective_bound := by norm_num [camera,axis_norm]
  contraction := by norm_num

private def candidate (offset : ℝ) : GraphAdmission camera (clipped offset) 1 0 1 (1/4) where
  lipschitz := clipped_lipschitz offset
  lower_le_upper := by norm_num
  lower_bound := fun X => (clipped_bounds offset X).1
  upper_bound := fun X => (clipped_bounds offset X).2
  below_camera := by norm_num [camera]
  a0_nonneg := by norm_num
  perspective_bound := by norm_num [camera,axis_norm]
  contraction := by norm_num

private theorem ray_coordinate (z : ℝ) : rayHorizontal camera z 0 = -z/4 := by
  simp [rayHorizontal,raySlope,camera,axis]
  ring

private theorem primary_of_root {η : Horizontal → ℝ} {P : ℝ≥0} {l u a z : ℝ}
    (g : GraphAdmission camera η P l u a) (root : residual camera η z = 0) :
    primaryHeight g = z :=
  (residual_strictMono g).injective ((primaryHeight_spec g).2.trans root.symm)

private theorem flatZero_height : primaryHeight flatZero = 0 :=
  primary_of_root flatZero (by norm_num [FreeSurfacePerspectiveCamera.residual])

private theorem flatOne_height : primaryHeight flatOne = 1 :=
  primary_of_root flatOne (by norm_num [FreeSurfacePerspectiveCamera.residual])

/-- The camera ray has a nonzero horizontal component. -/
theorem nonzero_perspective : raySlope camera ≠ 0 := by
  intro zero
  have coordinate := congrArg (fun X : Horizontal => X 0) zero
  norm_num [raySlope,camera,axis] at coordinate

/-- The graphs disagree away from the selected hit, so a global zero error
premise would be false. The localized comparison still proves identical hits. -/
theorem zero_selected_error_with_nonzero_global_error :
    clipped 0 axis = 1 ∧
    (0:ℝ) = clipped 0 (horizontal (primaryPoint flatZero)) ∧
    primaryPoint flatZero = primaryPoint (candidate 0) := by
  have selected : (0:ℝ) = clipped 0 (horizontal (primaryPoint flatZero)) := by
    simp only [primaryPoint,horizontal_lift,clipped]
    rw [flatZero_height,ray_coordinate]
    norm_num
  refine ⟨by norm_num [clipped,axis],selected,?_⟩
  exact primary_points_eq_of_height_eq_at_actual flatZero (candidate 0) selected

private theorem shifted_height : primaryHeight (candidate (1/2)) = 2/5 := by
  apply primary_of_root
  norm_num [FreeSurfacePerspectiveCamera.residual,clipped,ray_coordinate]

/-- The same pair has distinct height discrepancies at the two actual hits.
The flat graph and candidate also have different admitted slope constants. -/
theorem asymmetric_selected_errors :
    |(1:ℝ)-clipped (1/2) (horizontal (primaryPoint flatOne))| = 3/4 ∧
    |(1:ℝ)-clipped (1/2) (horizontal (primaryPoint (candidate (1/2))))| = 3/5 ∧
    primaryHeight flatOne-primaryHeight (candidate (1/2)) = 3/5 := by
  norm_num [primaryPoint,flatOne_height,shifted_height,clipped,ray_coordinate]

/-- Reversing the roles uses the flat graph's denominator one and the error
at the shifted candidate hit, recovering the exact vertical displacement. -/
theorem reversed_height_bound_is_sharp :
    |primaryHeight flatOne-primaryHeight (candidate (1/2))| =
      |(1:ℝ)-clipped (1/2) (horizontal (primaryPoint (candidate (1/2))))| ∧
    |primaryHeight flatOne-primaryHeight (candidate (1/2))| ≤ 3/5 := by
  have reversed := primary_height_displacement_at_actual (candidate (1/2)) flatOne
  norm_num [primaryPoint,flatOne_height,shifted_height,clipped,ray_coordinate] at reversed ⊢

end
end Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.nonzero_perspective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.nonzero_perspective
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.zero_selected_error_with_nonzero_global_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.zero_selected_error_with_nonzero_global_error
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.asymmetric_selected_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.asymmetric_selected_errors
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.reversed_height_bound_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalErrorRegressions.reversed_height_bound_is_sharp
