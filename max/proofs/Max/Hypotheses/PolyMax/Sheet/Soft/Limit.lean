import Max.Hypotheses.PolyMax.Sheet.Soft.Local

/-! # The simple limiting root at infinity

After the outer change of scale the limiting field is a positive
scalar times M v − ‖v‖² e, where M is the total charge. At M e its
derivative, before multiplication by the scalar, is M times a reflection.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Soft.Outer

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def axis : Space := EuclideanSpace.single 0 1

theorem axis_unit : ‖axis‖ = 1 := by simp [axis]

theorem center_ne {M : ℝ} (mass : M ≠ 0) : M • axis ≠ 0 := by
  apply smul_ne_zero mass
  exact norm_ne_zero_iff.mp (by rw [axis_unit]; norm_num)

private def model (M : ℝ) (v : Space) := M • v - ‖v‖^2 • axis

private theorem model_zero (M : ℝ) : model M (M • axis) = 0 := by
  rw [model,norm_smul,axis_unit,mul_one,Real.norm_eq_abs,sq_abs,smul_smul,sq,sub_self]

private theorem model_simple {M : ℝ} (mass : M ≠ 0) :
    Function.Bijective (fderiv ℝ (model M) (M • axis)) := by
  let v := M • axis
  let A := fderiv ℝ (model M) v
  have action (x : Space) : A x = M • x - (2 * (M * x 0)) • axis := by
    have d := hasFDerivAt_id (𝕜 := ℝ) v
    have h := (d.const_smul M).sub (d.norm_sq.smul_const axis)
    change fderiv ℝ ((M • (id : Space → Space)) - (fun y => ‖id y‖^2 • axis)) v x = _
    rw [h.fderiv]
    simp [v,axis,EuclideanSpace.inner_single_left,two_mul]
  have inj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    rw [action,sub_eq_zero] at hx
    have eq := congrArg (fun y : Space => y 0) hx
    have z : M * x 0 = 0 := by
      simp [axis] at eq
      linarith
    rw [z,mul_zero,zero_smul] at hx
    exact (smul_eq_zero_iff_right mass).mp hx
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem limit_simple {M : ℝ} (mass : M ≠ 0) :
    Simple (fun v => (‖v‖ ^ 3)⁻¹ • (M • v - ‖v‖ ^ 2 • axis)) (M • axis) := by
  let v := M • axis
  let c (x : Space) := (‖x‖ ^ 3)⁻¹
  have nz : v ≠ 0 := center_ne mass
  have dc : DifferentiableAt ℝ c v :=
    ((differentiableAt_id.norm ℝ nz).pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))
  have dm : DifferentiableAt ℝ (model M) v := by
    have d := hasFDerivAt_id (𝕜 := ℝ) v
    exact ((d.const_smul M).sub (d.norm_sq.smul_const axis)).differentiableAt
  have ne : c v ≠ 0 := inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))
  change Simple (c • model M) v
  have zero : model M v = 0 := model_zero M
  refine ⟨show c v • model M v = 0 by rw [zero,smul_zero],?_⟩
  have d := dc.hasFDerivAt.smul dm.hasFDerivAt
  rw [d.fderiv,zero,ContinuousLinearMap.smulRight_zero,add_zero]
  exact (MulAction.bijective₀ ne).comp (model_simple mass)

end
end Max.Hypotheses.PolyMax.Sheet.Soft.Outer
