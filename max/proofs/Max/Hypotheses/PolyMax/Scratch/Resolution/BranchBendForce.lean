import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspSmooth
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveAxial

/-! # Measuring the bend by the transverse field on the straight line

The difference between the actual inverse path and the straight line
is horizontal. Its size is controlled by the horizontal field alone.
The derivative of that same horizontal field also gives the entire
first-order correction in the remaining scalar equation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendForce

open Electrostatics SplitScale BranchCone BranchChartPlane BranchChartLine BranchChart
open HeightAdaptiveAxial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e v : Space} {t : ℝ}

def transverse (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (t : ℝ) :=
  perp e (field p q (x+t • e))

private def projectPlane (e : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - along e

theorem line (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e : Space) :
    AnalyticAt ℝ (fun t : ℝ => field p q (x+t • e)) 0 := by
  have straight : AnalyticAt ℝ (fun t : ℝ => x + t • e) 0 := by fun_prop
  exact AnalyticAt.comp (f := fun t : ℝ => x + t • e)
    (analyticAt_field (p := p) (x := x+(0:ℝ) • e) (by simpa using off) q) straight

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e : Space) :
    AnalyticAt ℝ (transverse p q x e) 0 := by
  have proj : AnalyticAt ℝ (projectPlane e) (field p q (x+(0:ℝ) • e)) :=
    (projectPlane e).contDiff.contDiffAt.analyticAt
  exact AnalyticAt.comp (f := fun t : ℝ => field p q (x+t • e)) proj (line off q e)

theorem scalar (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e : Space) :
    AnalyticAt ℝ (curve p q x e) 0 := by
  have proj : AnalyticAt ℝ (innerSL ℝ e) (field p q (x+(0:ℝ) • e)) :=
    (innerSL ℝ e).contDiff.contDiffAt.analyticAt
  rw [show curve p q x e = (innerSL ℝ e) ∘ (fun t : ℝ => field p q (x+t • e)) by
    funext t; exact real_inner_comm ..]
  exact AnalyticAt.comp (f := fun t : ℝ => field p q (x+t • e)) proj (line off q e)

theorem tangent (off : ∀ i, x+t • e ≠ p i) (q : Fin n → ℝ) :
    deriv (transverse p q x e) t = perp e (fderiv ℝ (field p q) (x+t • e) e) := by
  have lin : HasDerivAt (fun s : ℝ => x+s • e) e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
  have d := (analyticAt_field off q).differentiableAt.hasFDerivAt.comp_hasDerivAt t lin
  exact ((projectPlane e).hasFDerivAt.comp_hasDerivAt t d).deriv

theorem correction (off : ∀ i, x+t • e ≠ p i) (q : Fin n → ℝ) (orth : ⟪e,v⟫ = 0) :
    ⟪e,fderiv ℝ (field p q) (x+t • e) v⟫ = ⟪deriv (transverse p q x e) t,v⟫ := by
  rw [← symmetric_fderiv_field off q,tangent off,perp,inner_sub_left,real_inner_smul_left,
    orth,mul_zero,sub_zero]

variable [NeZero n] (C : Param p q x e L M)

def offset (t : ℝ) := path C t - (x+t • e)

theorem orthogonal (near : |t| ≤ radius p x M) : ⟪e,offset C t⟫ = 0 := by
  have ax := axial C (axis_mem C (abs_le.mp near))
  rw [height,inner_sub_right] at ax
  rw [offset,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,C.axis.1]
  linarith

include C in
theorem distance (near : |t| ≤ radius p x M) : dist x (x+t • e) ≤ reach p x M := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,C.axis.1,mul_one]
  unfold radius at near
  linarith [reach_pos C.root.1 M]

theorem bound (near : |t| ≤ radius p x M) :
    ‖offset C t‖ ≤ 2*‖C.B‖*‖transverse p q x e t‖ := by
  have mem := axis_mem C (abs_le.mp near)
  have low := BranchChartMap.lower C.live C.root.1 C.inv C.le (inside C mem).le (distance C near)
  rw [dist_eq_norm,project C mem,BranchChartMap.coord,height,add_sub_cancel_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,C.axis.1,one_pow,mul_one,
    add_sub_cancel_left] at low
  have h := C.B.le_opNorm (transverse p q x e t)
  rw [transverse,perp,map_sub,map_smul,C.inv.zero,smul_zero,sub_zero] at h
  exact low.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendForce
