import Navier.Semantics.FreeSurfacePerspectiveCamera

/-! Primary-hit displacement from the height discrepancy at the actual hit.
The two graph admissions share the physical camera but may have different
height brackets, slope bounds and contraction constants. No uniform error,
shared hit, acquisition measure or reflected-response bound is assumed. -/

namespace Navier.Semantics.FreeSurfacePerspectiveLocalError

open Set TractionCapBoundary FreeSurfacePerspectiveCamera
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {c : Camera} {η ζ : Horizontal → ℝ}
  {Pη Pζ : ℝ≥0} {lowerη upperη aη lowerζ upperζ aζ : ℝ}

/-- Candidate contraction converts its residual at any height into distance
to its proved primary root. The height need not lie in its root bracket. -/
theorem height_displacement_of_residual
    (g : GraphAdmission c ζ Pζ lowerζ upperζ aζ) (z : ℝ) :
    |z-primaryHeight g| ≤ |residual c ζ z|/(1-aζ*(Pζ:ℝ)) := by
  have root := (primaryHeight_spec g).2
  apply (le_div_iff₀ (sub_pos.mpr g.contraction)).mpr
  by_cases ordered : z ≤ primaryHeight g
  · have growth := residual_growth g ordered
    rw [root,zero_sub] at growth
    rw [abs_of_nonpos (sub_nonpos.mpr ordered)]
    nlinarith [neg_le_abs (residual c ζ z)]
  · have ordered' : primaryHeight g ≤ z := (lt_of_not_ge ordered).le
    have growth := residual_growth g ordered'
    rw [root,sub_zero] at growth
    rw [abs_of_nonneg (sub_nonneg.mpr ordered')]
    nlinarith [le_abs_self (residual c ζ z)]

/-- Only the height discrepancy at the actual primary hit is consumed.
The denominator belongs to the candidate graph, whose residual is inverted. -/
theorem primary_height_displacement_at_actual
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ) :
    |primaryHeight gη-primaryHeight gζ| ≤
      |η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))| /
        (1-aζ*(Pζ:ℝ)) := by
  have actualRoot : primaryHeight gη = η (rayHorizontal c (primaryHeight gη)) :=
    sub_eq_zero.mp (primaryHeight_spec gη).2
  have same : residual c ζ (primaryHeight gη) =
      η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη)) := by
    simp only [FreeSurfacePerspectiveCamera.residual,primaryPoint,horizontal_lift]
    exact congrArg (fun z => z-ζ (rayHorizontal c (primaryHeight gη))) actualRoot
  simpa only [same] using height_displacement_of_residual gζ (primaryHeight gη)

theorem primary_horizontal_displacement_at_actual
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ) :
    ‖horizontal (primaryPoint gη)-horizontal (primaryPoint gζ)‖ ≤
      aζ * |η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))| /
        (1-aζ*(Pζ:ℝ)) := by
  simp only [primaryPoint,horizontal_lift,rayHorizontal_distance]
  have height := primary_height_displacement_at_actual gη gζ
  have ray : ‖raySlope c‖ ≤ aζ := by rw [raySlope_norm]; exact gζ.perspective_bound
  calc
    _ ≤ |primaryHeight gη-primaryHeight gζ| * aζ :=
      mul_le_mul_of_nonneg_left ray (abs_nonneg _)
    _ ≤ (|η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))| /
        (1-aζ*(Pζ:ℝ)))*aζ := mul_le_mul_of_nonneg_right height gζ.a0_nonneg
    _ = _ := by simp only [primaryPoint,horizontal_lift]; ring

theorem primary_point_displacement_at_actual
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ) :
    ‖primaryPoint gη-primaryPoint gζ‖ ≤
      Real.sqrt (1+aζ^2) *
        |η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))| /
          (1-aζ*(Pζ:ℝ)) := by
  let e := |η (horizontal (primaryPoint gη))-ζ (horizontal (primaryPoint gη))|
  let A := e/(1-aζ*(Pζ:ℝ))
  have nonnegative : 0 ≤ A := div_nonneg (abs_nonneg _) (sub_pos.mpr gζ.contraction).le
  have horizontal := primary_horizontal_displacement_at_actual gη gζ
  have height := primary_height_displacement_at_actual gη gζ
  have horizontal' :
      ‖rayHorizontal c (primaryHeight gη)-rayHorizontal c (primaryHeight gζ)‖ ≤ aζ*A := by
    simpa only [primaryPoint,horizontal_lift,A,e,mul_div_assoc] using horizontal
  have height' : |primaryHeight gη-primaryHeight gζ| ≤ A := height
  have rootSquare : Real.sqrt (1+aζ^2)^2 = 1+aζ^2 := Real.sq_sqrt (by positivity)
  have rootNonnegative := Real.sqrt_nonneg (1+aζ^2)
  have horizontalSquare := pow_le_pow_left₀ (norm_nonneg _) horizontal' 2
  have heightSquare := pow_le_pow_left₀ (abs_nonneg _) height' 2
  have squared : ‖primaryPoint gη-primaryPoint gζ‖^2 ≤ (Real.sqrt (1+aζ^2)*A)^2 := by
    unfold primaryPoint
    rw [lift_sub,lift_norm_sq]
    rw [sq_abs] at heightSquare
    nlinarith
  have bound : ‖primaryPoint gη-primaryPoint gζ‖ ≤ Real.sqrt (1+aζ^2)*A := by
    nlinarith [norm_nonneg (primaryPoint gη-primaryPoint gζ),
      mul_nonneg rootNonnegative nonnegative]
  simpa only [A,e,mul_div_assoc] using bound

/-- A declared actual hit can be used without replacing either primary map. -/
theorem primary_point_displacement_at_hit
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ) (X : Horizontal)
    (actualHit : horizontal (primaryPoint gη) = X) :
    ‖primaryPoint gη-primaryPoint gζ‖ ≤
      Real.sqrt (1+aζ^2)*|η X-ζ X|/(1-aζ*(Pζ:ℝ)) := by
  simpa only [actualHit] using primary_point_displacement_at_actual gη gζ

/-- Swapping the graph roles changes both the evaluation hit and conditioning.
No equality between the two local discrepancies is asserted. -/
theorem primary_point_displacement_at_candidate
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ) :
    ‖primaryPoint gη-primaryPoint gζ‖ ≤
      Real.sqrt (1+aη^2) *
        |η (horizontal (primaryPoint gζ))-ζ (horizontal (primaryPoint gζ))| /
          (1-aη*(Pη:ℝ)) := by
  have bound := primary_point_displacement_at_actual gζ gη
  rw [norm_sub_rev] at bound
  simpa only [abs_sub_comm] using bound

theorem primary_points_eq_of_height_eq_at_actual
    (gη : GraphAdmission c η Pη lowerη upperη aη)
    (gζ : GraphAdmission c ζ Pζ lowerζ upperζ aζ)
    (equal : η (horizontal (primaryPoint gη)) = ζ (horizontal (primaryPoint gη))) :
    primaryPoint gη = primaryPoint gζ := by
  have bound := primary_point_displacement_at_actual gη gζ
  have zero : ‖primaryPoint gη-primaryPoint gζ‖ ≤ 0 := by
    simpa only [equal,sub_self,abs_zero,mul_zero,zero_div] using bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm zero (norm_nonneg _)))

end
end Navier.Semantics.FreeSurfacePerspectiveLocalError

/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.height_displacement_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.height_displacement_of_residual
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_height_displacement_at_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_height_displacement_at_actual
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_horizontal_displacement_at_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_horizontal_displacement_at_actual
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_actual
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_hit
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_point_displacement_at_candidate
/-- info: 'Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_points_eq_of_height_eq_at_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePerspectiveLocalError.primary_points_eq_of_height_eq_at_actual
