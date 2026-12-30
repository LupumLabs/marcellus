import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentActual
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSignal

/-! # Comparing the two exact interior modes against a null direction

If either ideal Jacobian is nearly null on a unit vector, its cubic
is small relative to the residual. This holds for a signed monopole
and for the dipole in any direction. We use both comparisons on the
same actual kernel vector, without a singular-value assumption.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentModes

open Conditioned.WeakSite RayEquatorMixed RayMomentActual
open Resolution.BranchCuspTensor Resolution.BranchCuspImplicit
open RayAdjugate
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x e : Space} {C : ℝ}

theorem lower (hx : x ≠ 0) (he : ‖e‖ = 1) (q : ℝ) :
    |q| / ‖x‖^3 ≤ ‖(q • L x) e‖ := by
  have eq : Resolution.BranchCuspKernel.kernel = source 1 := by
    funext z
    simp [Resolution.BranchCuspKernel.kernel,source]
  rw [L,eq,(hasFDerivAt_source _ hx).fderiv,_root_.smul_apply,norm_smul,Real.norm_eq_abs]
  simpa only [abs_one,he,mul_one,mul_one_div] using
    mul_le_mul_of_nonneg_left (derivative_lower 1 hx e) (abs_nonneg q)

theorem eval (he : ‖e‖ = 1) (K : Bilinear) : |⟪e,K e e⟫| ≤ ‖K‖ := by
  simpa only [he,one_mul,mul_one] using RayExposeControl.estimate K e e e

theorem mono (h : Constants C) (hx : x ≠ 0) (he : ‖e‖ = 1) (q : ℝ) :
    ‖x‖ * |⟪e,(q • B x) e e⟫| ≤ C * ‖(q • L x) e‖ := by
  have le := mul_le_mul_of_nonneg_left (lower hx he q) (zero_le_one.trans h.first.one)
  have p := norm_pos_iff.mpr hx
  apply (mul_le_mul_of_nonneg_left (eval he _) p.le).trans
  have b := RayMomentError.mono (k := 1) (x := x) (c := 0) h.second
    (by rwa [dist_zero_right]) q
  rw [dist_zero_right,pow_one,sub_zero] at b
  exact b.trans le

theorem null {A M N : End} (he : ‖e‖ = 1) (kill : A e = 0) :
    ‖M e‖ ≤ ‖A-M-N‖ + ‖N‖ ∧ ‖N e‖ ≤ ‖A-M-N‖ + ‖M‖ := by
  have cost := (A-M-N).le_opNorm e
  rw [_root_.sub_apply,_root_.sub_apply,kill,zero_sub,sub_eq_add_neg,← neg_add,
    norm_neg,he,mul_one] at cost
  have m := M.le_opNorm e
  have n := N.le_opNorm e
  rw [he,mul_one] at m n
  constructor
  · simpa only [add_sub_cancel_right] using
      (norm_sub_le (M e + N e) (N e)).trans (add_le_add cost n)
  simpa only [add_sub_cancel_left] using
    (norm_sub_le (M e + N e) (M e)).trans (add_le_add cost m)

theorem cubic (he : ‖e‖ = 1) (F M N : Bilinear) :
    |⟪e,F e e⟫| ≤ ‖F-M-N‖ + |⟪e,M e e⟫| + |⟪e,N e e⟫| := by
  have h := eval he (F-M-N)
  rw [_root_.sub_apply,_root_.sub_apply,_root_.sub_apply,_root_.sub_apply,inner_sub_right,
    inner_sub_right] at h
  have step (u v : ℝ) : |u| ≤ |u-v|+|v| := by
    simpa only [sub_add_cancel] using abs_add_le (u-v) v
  linarith only [h,step ⟪e,F e e⟫ ⟪e,M e e⟫,step (⟪e,F e e⟫-⟪e,M e e⟫) ⟪e,N e e⟫]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentModes
