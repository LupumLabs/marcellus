import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleField

/-! # The tangent kills the observer motion

The scaled tangent has axial coordinate 1−8b, and its projection
against the ith displacement is −7t times the squared base distance.
Consequently it kills the entire spatial derivative at a balanced
circle, irrespective of how the observation moves with the input.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTangent

open Electrostatics BranchCircleFrame BranchCircleField Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e u : Space}
  {t : ℝ} (h : Frame p x e u)

def tangent (e u : Space) (t : ℝ) := (1-8*bump t) • e + (8*t) • u

include h in
theorem axis (t : ℝ) : ⟪tangent e u t,e⟫ = 1-8*bump t := by
  rw [real_inner_comm]
  simp [tangent,inner_add_right,real_inner_smul_right,h.unit,h.orth]

include h in
theorem projection (i : Fin n) (t : ℝ) :
    ⟪tangent e u t,point x e u t-p i⟫ = -7*t*dist x (p i)^2 := by
  have a : 8*⟪u,x-p i⟫ = -(1+7*dist x (p i)^2) := by
    rw [← neg_sub,inner_neg_right,mul_neg,h.law]
  rw [show point x e u t-p i = x-p i + (bump t • u+t • e) by unfold point; abel]
  simp only [tangent,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,h.unit,h.horiz,h.plane i,
    real_inner_comm e u,h.orth]
  linear_combination t*a

include h in
theorem kernel (root : Equilibrium p q x) (zero : value p q x = 0)
    (near : |t| ≤ 1/8) (v : Space) :
    ⟪tangent e u t,fderiv ℝ (field p q) (point x e u t) v⟫ = 0 := by
  let P := point x e u t
  let D := BranchCircleFrame.scale t
  let T := tangent e u t
  have dp : 0 < D := lt_of_lt_of_le (by norm_num) (positive near).1
  have eq : ⟪T,fderiv ℝ (field p q) P v⟫ =
      (value p q x / D^3)*⟪T,v⟫ + 21*t/D^2*⟪field p q P,v⟫ := by
    rw [fderiv_field (away h near),jacobian_apply,inner_sum,value,field,sum_inner,
      sum_div,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have d := dist_ne_zero.mpr (off h i)
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_left,projection h,weight,weight,scaled h near]
    dsimp only [D] at dp ⊢
    field_simp
    ring
  have eqP := ((equilibrium h root near).mpr (.inl zero)).2
  rw [show field p q (point x e u t) = 0 from eqP] at eq
  simpa only [zero,zero_div,zero_mul,inner_zero_left,mul_zero,add_zero] using eq

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTangent
