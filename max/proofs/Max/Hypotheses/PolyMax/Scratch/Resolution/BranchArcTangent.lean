import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcChart

/-! # The exact scaled tangent of the balanced arc

The rational denominator squared is absorbed into T. This vector
kills the field derivative at the actual point of the arc for every
parameter value, with no local chart or rank hypothesis required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTangent

open Electrostatics BranchArcFrame
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space} {a b : ℝ}

def T (e v : Space) (t : ℝ) := (1-‖v‖^2*t^2) • e + (2*t) • v

def S (v : Space) (a b t : ℝ) := a+2*b*t-a*‖v‖^2*t^2

theorem along (h : Frame p x e v a b) (t : ℝ) :
    ⟪T e v t,e⟫ = 1-‖v‖^2*t^2 := by
  rw [T,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm e v,h.ortho,real_inner_self_eq_norm_sq,h.unit]
  ring

theorem radial (h : Frame p x e v a b) (t : ℝ) :
    ⟪T e v t,step e v t⟫ = t := by
  rw [step,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,along h,T,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,h.ortho,real_inner_self_eq_norm_sq]
  have hp := Hpos v t
  field_simp
  unfold H
  ring

theorem sample (h : Frame p x e v a b) (t : ℝ) (i : Fin n) :
    ⟪T e v t,point x e v t-p i⟫ = S v a b t * dist x (p i)^2 / 2 := by
  rw [point,add_sub_right_comm,inner_add_right,radial h,T,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,S]
  linear_combination (1-‖v‖^2*t^2)/2 * h.tangent i + t * h.bend i

theorem equilibrium (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0) (t : ℝ) :
    Equilibrium p q (point x e v t) :=
  BranchCircleSites.preserve root zero (pos h t) fun i => (scaled h i t).trans (mul_comm ..)

theorem sum (h : Frame p x e v a b) (zero : ∑ i, weight p q x i = 0) (t : ℝ) :
    ∑ i, weight p q (point x e v t) i = 0 := by
  simp only [weight,scaled h,mul_pow,div_mul_eq_div_div,← Finset.sum_div]
  change (∑ i, weight p q x i) / _ = _
  rw [zero,zero_div]

theorem kill (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0) (t : ℝ) :
    fderiv ℝ (field p q) (point x e v t) (T e v t) = 0 := by
  apply BranchArcKernel.kernel (equilibrium h root zero t) (sum h zero t)
    (a := S v a b t / (2*BranchArcFrame.scale v a b t^2))
  intro i
  rw [BranchArcKernel.rate,sample h,scaled h]
  have hp := pos h t
  have dp := dist_pos.mpr (root.1 i)
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTangent
