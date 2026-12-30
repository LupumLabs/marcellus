import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate the kernel angle from the transverse spatial response

A small force row can cancel a transverse vector only against a
multiple of the site direction. Projection onto the kernel limits
that multiple. The remaining spatial displacement is nearly axial,
where the determinant row detects it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAngle

open Real

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {δ ε M R C t a : ℝ} {e v u w X : Space}

theorem transverse (p : 0 < δ) (small : δ ≤ 1) (pos : 0 < M)
    (unit : ‖v‖ = 1) (rad : ‖e‖ = 1) (angle : δ ≤ |⟪v,e⟫|)
    (orth : ⟪v,X⟫ = 0) (gain : δ*M*‖w‖ ≤ ‖X‖)
    (near : ‖X + a • e‖ ≤ 3*ε*M) : δ^2*‖w‖ ≤ 6*ε := by
  have h := abs_real_inner_le_norm v (X + a • e)
  rw [inner_add_right,orth,zero_add,real_inner_smul_right,abs_mul,unit,one_mul] at h
  have pay := (mul_le_mul_of_nonneg_left angle (abs_nonneg a)).trans (h.trans near)
  have triangle := norm_sub_le (X + a • e) (a • e)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,rad,mul_one] at triangle
  have cheap : δ*‖X + a • e‖ ≤ 3*ε*M :=
    (mul_le_of_le_one_left (norm_nonneg _) small).trans near
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left (gain.trans triangle) p.le,cheap,pay]

theorem along {L : Space →L[ℝ] ℝ} (p : 0 < δ) (small : δ ≤ 1) (pos : 0 < R)
    (cp : 1 ≤ C) (ep : 0 ≤ ε) (unit : ‖u‖ = 1) (axis : ‖v‖ = 1)
    (split : u = w + t • v) (close : δ^2*‖w‖ ≤ 6*ε)
    (upper : ∀ y, |L y| ≤ C*R*‖y‖) (lower : δ*R ≤ |L v|) (low : |L u| ≤ ε*R) :
    δ^3 ≤ (1+12*C)*ε := by
  have len := norm_add_le w (t • v)
  rw [← split,unit,norm_smul,Real.norm_eq_abs,axis,mul_one] at len
  have h := abs_sub (L u) (L w)
  have eq : L u - L w = t * L v := by
    rw [split,map_add,map_smul,smul_eq_mul,add_sub_cancel_left]
  rw [eq,abs_mul] at h
  have le := (mul_le_mul_of_nonneg_left lower (abs_nonneg t)).trans
    (h.trans (add_le_add low (upper w)))
  have base : δ*R ≤ ε*R + 2*C*R*‖w‖ := by
    have miss := mul_le_mul_of_nonneg_left len (show 0 ≤ δ*R by positivity)
    have mono := mul_le_mul_of_nonneg_right (small.trans cp)
      (show 0 ≤ R*‖w‖ by positivity)
    linarith only [le,miss,mono]
  have lo : δ^2*ε*R ≤ ε*R := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ep (by nlinarith)) pos.le
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left base (sq_nonneg δ),lo,
    mul_le_mul_of_nonneg_left close (show 0 ≤ C*R by positivity)]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAngle
