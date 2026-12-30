import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayBracket
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplaySharp
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDirected

/-! # The same normalized Jacobian and different oriented cubics

Every simple turn on the test interval satisfies the physical augmented fold
test. Its kernel axis, normalized transverse derivative and radial direction
are independent of its position. Only the true kernel is used to pass from
the varying demanded charge to the fixed-charge spatial cubic.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayOrdinary

open Electrostatics Challenge ReplaySites ReplayAxis ReplayTurn Filter Topology

set_option autoImplicit false
noncomputable section


open scoped RealInnerProductSpace
attribute [local simp] Matrix.cons_val_two

variable {s : ℝ}

theorem constant (h : Inside s) (z : turn s = 0) :
    HasDerivAt (fun y => axial y (demand s)) (ReplayTurn.scale s * speed s) s := by
  have d : HasDerivAt demand 0 s := by
    simpa only [flat h z,mul_zero] using ReplayCalculus.dd h
  have a := sub_pos.mpr h.2
  have e := ((d.sub_const (demand s)).div (((hasDerivAt_id' s).const_sub 1).pow 3)
    (pow_ne_zero _ a.ne')).const_mul 2
  have k : HasDerivAt (fun y => 2 * ((demand y - demand s)/(1-y)^3)) 0 s := by
    simpa using e
  have c := (along h z).fun_add k
  rw [add_zero] at c
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  unfold axial base
  ring

theorem cubic (h : Inside s) (z : turn s = 0) :
    FoldDetRate.cubic p (q (demand s)) (point s) axis = ReplayTurn.scale s * speed s := by
  have d : HasDerivAt point axis s := by
    simpa only [funext vector,one_smul] using ((hasDerivAt_id' s).smul_const axis)
  have a := FoldTangent.along (off h) (q (demand s)) rfl d (hasDerivAt_const s axis)
  have b : HasDerivAt (fun y => jacobian p (q (demand s)) (point y) axis)
      ((ReplayTurn.scale s * speed s) • axis) s := by
    refine ((constant h z).smul_const axis).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
    rw [derivative hy]
    ext i
    fin_cases i <;> norm_num [axis,point]
  have e := a.unique b
  simp only [map_zero,add_zero,FoldTangent.second] at e
  rw [FoldDetRate.cubic,e,ReplayKernel.inner,PiLp.smul_apply,smul_eq_mul]
  exact mul_one _

theorem radial (h : Inside s) :
    FoldHeight.radial p 0 (point s) axis = -1/(1-s)^2 := by
  have a := sub_pos.mpr h.2
  rw [FoldHeight.radial,ReplayKernel.inner,Polar.ray,distance h]
  simp [p,gaps,point]
  field_simp
  ring

theorem direction (h : Inside s) : FoldResponse.direction p 0 (point s) = -axis := by
  have a := sub_pos.mpr h.2
  rw [FoldResponse.direction,EventModel.r2,Polar.ray,distance h]
  ext i
  fin_cases i <;> norm_num [axis,p,gaps,point]
  field_simp
  ring

theorem matrix (h : Inside s) (z : turn s = 0) (v : Space) :
    jacobian p (q (demand s)) (point s) v =
      (radius s^5)⁻¹ • jacobian p (q 1) (point 0) v := by
  obtain ⟨b,c⟩ := ReplayTurn.transverse (flat h z)
  rw [derivative h,flat h z,b,c,ReplayKernel.fixed]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring

theorem rank (h : Inside s) (z : turn s = 0) :
    FoldOrdinary.Axis p (q (demand s)) (point s) axis := by
  intro w a
  rw [matrix h z,smul_eq_zero] at a
  exact ⟨w 0,ReplayKernel.horizontal w
    (a.resolve_left (inv_ne_zero (pow_ne_zero _ (radius_pos s).ne')))⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayOrdinary
