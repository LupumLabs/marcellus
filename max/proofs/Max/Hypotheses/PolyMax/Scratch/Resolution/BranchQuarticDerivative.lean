import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticNormal

/-! # Differentiating the directional second response

The derivative of the second angular moment in an arbitrary spatial
direction is the partially polarized quartic, with Taylor factor six.
All derivatives here are those of the physical Coulomb field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticDerivative

open Electrostatics NormedSpace BranchMoment BranchQuarticTensor
open BranchCuspImplicit Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a : Space}

private theorem path (x v : Space) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

private theorem radius (off : x ≠ a) (z : Space) :
    HasDerivAt (fun s : ℝ => dist (x + s • z) a) ⟪normalize (x-a),z⟫ 0 := by
  have h := ((path x z).sub_const a).norm_sq.sqrt (by
    simp only [zero_smul,add_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
  simp only [zero_smul,add_zero,Real.sqrt_sq dist_nonneg,← dist_eq_norm] at h
  apply h.congr_deriv
  rw [NormedSpace.normalize,real_inner_smul_left,← dist_eq_norm]
  have ne := dist_ne_zero.mpr off
  field_simp

private theorem angle (off : x ≠ a) (z v : Space) :
    HasDerivAt (fun s : ℝ => ⟪normalize (x + s • z - a),v⟫)
      ((⟪z,v⟫ - ⟪normalize (x-a),z⟫ * ⟪normalize (x-a),v⟫) / dist x a) 0 := by
  have h := (((path x z).sub_const a).inner ℝ (hasDerivAt_const 0 v)).fun_div (radius off z)
    (by simpa only [zero_smul,add_zero] using dist_ne_zero.mpr off)
  simp only [NormedSpace.normalize,real_inner_smul_left,← dist_eq_norm,inv_mul_eq_div]
  apply h.congr_deriv
  simp only [zero_smul,add_zero,inner_zero_right,add_zero,NormedSpace.normalize,
    real_inner_smul_left,← dist_eq_norm]
  have ne := dist_ne_zero.mpr off
  field_simp
  ring

private theorem single (off : x ≠ a) (b : ℝ) (z v w : Space) :
    HasDerivAt (fun s : ℝ => b / dist (x+s • z) a^4 *
        angular (normalize (x+s • z-a)) v w)
      (6 * (b / dist x a^5 * piece (normalize (x-a)) w z v v)) 0 := by
  have dr := radius off z
  have A := angle off z v
  have B := angle off z w
  have ne := dist_ne_zero.mpr off
  have k := (hasDerivAt_const 0 b).fun_div (dr.fun_pow 4)
    (by simpa only [zero_smul,add_zero] using pow_ne_zero 4 ne)
  have h := k.fun_mul ((((A.fun_pow 2).const_mul 15).fun_mul B).fun_sub
    (((B.const_mul (‖v‖^2)).fun_add ((A.const_mul 2).mul_const ⟪w,v⟫)).const_mul 3))
  simp only [angular,real_inner_comm (NormedSpace.normalize _) w]
  apply h.congr_deriv
  simp only [zero_smul,add_zero,piece,real_inner_self_eq_norm_sq,
    real_inner_comm v w,real_inner_comm z w]
  field_simp
  ring

theorem variation (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (z v w : Space) :
    HasDerivAt (fun s : ℝ => moment p q (x+s • z) v w)
      (6 * form (fun i => normalize (x-p i)) (fun i => q i / dist x (p i)^5) w z v v) 0 := by
  rw [form,Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => single (off i) (q i) z v w

theorem along (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (z v w : Space) :
    HasDerivAt (fun t : ℝ => H p q (x+t • z) v w) (T p q x z v w) 0 := by
  have eq : x + (0:ℝ) • z = x := by simp
  have h : HasFDerivAt (H p q) (T p q x) x :=
    (analyticAt_field off q).fderiv.fderiv.differentiableAt.hasFDerivAt
  have d := HasFDerivAt.comp_hasDerivAt_of_eq (l := H p q) (l' := T p q x)
    (f := fun t : ℝ => x+t • z) (f' := z) 0 h (path x z) eq.symm
  simpa only [map_zero,add_zero,Function.comp_apply] using
    (d.clm_apply (hasDerivAt_const 0 v)).clm_apply (hasDerivAt_const 0 w)

theorem diagonal (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (z v w : Space) :
    ⟪w,T p q x z v v⟫ =
      6 * form (fun i => normalize (x-p i)) (fun i => q i / dist x (p i)^5) w z v v := by
  have d := (hasDerivAt_const 0 w).inner ℝ (along off q z v v)
  have eq : (fun t : ℝ => ⟪w,H p q (x+t • z) v v⟫) =ᶠ[𝓝 (0:ℝ)]
      fun t => moment p q (x+t • z) v w := by
    filter_upwards [(BranchFlatRayAxis.along off q z).2] with t ht
    rw [BranchFlatRayAxis.diagonal ht,real_inner_smul_right,BranchFlatField.projection]
  simpa only [add_zero,inner_zero_left] using
    d.unique ((variation off q z v w).congr_of_eventuallyEq eq)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticDerivative
