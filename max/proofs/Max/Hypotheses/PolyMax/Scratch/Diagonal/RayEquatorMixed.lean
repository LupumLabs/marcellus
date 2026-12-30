import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive

/-! # The mixed Jacobian of a first spatial moment

At a unit displacement x the dipole in direction v has Jacobian
D²K(x)(v,·). Its tested null residual controls the radial component
of v. The bound is absolute even at the equator, with no division by
the strength or the angle to the candidate kernel.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorMixed

open Electrostatics Resolution Resolution.BranchCuspKernel Resolution.BranchCuspImplicit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev L := fderiv ℝ kernel
abbrev B := fderiv ℝ L
abbrev D := fderiv ℝ B

variable {x e : Space}

theorem point : kernel = field (fun _ : Fin 1 => 0) (fun _ => 1) := by
  funext v
  simp [kernel,field,weight]

theorem diagonal (hx : x ≠ 0) (v w : Space) :
    ⟪w,B x v v⟫ = 1 / ‖x‖^4 * BranchMoment.angular (NormedSpace.normalize x) v w := by
  rw [B,L,point]
  simpa only [H,J,BranchMoment.moment,Finset.univ_unique,Finset.sum_singleton,
    dist_zero_right,sub_zero] using RayExposeFive.projection
    (p := fun _ : Fin 1 => 0) (fun _ => hx) (fun _ => 1) v w

theorem symmetric (hx : x ≠ 0) (v w : Space) : B x v w = B x w v := by
  rw [B,L,point]
  exact BranchCuspQuartic.symmetric (p := fun _ : Fin 1 => 0)
    (fun _ => hx) (fun _ => 1) w v

theorem mixed (hx : ‖x‖ = 1) (v e w : Space) :
    ⟪w,B x v e⟫ = 15 * ⟪x,v⟫ * ⟪x,e⟫ * ⟪w,x⟫ -
      3 * (⟪v,e⟫ * ⟪w,x⟫ + ⟪x,v⟫ * ⟪w,e⟫ + ⟪x,e⟫ * ⟪w,v⟫) := by
  have ne := norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; norm_num)
  have h := diagonal ne (v+e) w
  rw [map_add (B x),_root_.add_apply,map_add,map_add,symmetric ne e v,
    inner_add_right,inner_add_right,inner_add_right,diagonal ne,diagonal ne] at h
  simp only [NormedSpace.normalize,hx,inv_one,one_smul,one_pow,div_one,one_mul,
    BranchMoment.angular,norm_add_sq_real,inner_add_right] at h
  linarith only [h]

theorem along (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (v : Space) :
    ⟪e,B x v e⟫ - 2*⟪x,e⟫*⟪x,B x v e⟫ = -3 * (1 + ⟪x,e⟫^2) * ⟪x,v⟫ := by
  rw [mixed hx,mixed hx,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hx,he,real_inner_comm e x,real_inner_comm v e]
  ring

theorem radial_bound (hx : ‖x‖ = 1) (he : ‖e‖ = 1) (v : Space) :
    |⟪x,v⟫| ≤ ‖B x v e‖ := by
  have a : |⟪x,e⟫| ≤ 1 := (abs_real_inner_le_norm ..).trans_eq (by rw [hx,he,mul_one])
  have f := abs_real_inner_le_norm e (B x v e)
  have g := abs_real_inner_le_norm x (B x v e)
  rw [he,one_mul] at f
  rw [hx,one_mul] at g
  have h := abs_sub_le ⟪e,B x v e⟫ 0 (2*⟪x,e⟫*⟪x,B x v e⟫)
  rw [sub_zero,zero_sub,abs_neg] at h
  rw [along hx he,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    abs_of_nonneg (by positivity : 0 ≤ 1 + ⟪x,e⟫^2),abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have k := mul_le_mul a g (abs_nonneg _) zero_le_one
  linarith only [h,k,f,mul_nonneg (sq_nonneg ⟪x,e⟫) (abs_nonneg ⟪x,v⟫)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEquatorMixed
