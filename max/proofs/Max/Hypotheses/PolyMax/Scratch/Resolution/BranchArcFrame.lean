import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSites

/-! # A common rational arc for all four-site circle germs

Relative to the observation x, the two equations specify a tangent
and half the normal acceleration. The latter can vanish. We use t
as a rational parameter, allowing both a straight line and a circular
arc. Neither the sites nor the observer are placed in a fixed plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcFrame

open Electrostatics
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x e v : Space} {a b : ℝ}

structure Frame (p : Fin n → Space) (x e v : Space) (a b : ℝ) : Prop where
  unit : ‖e‖ = 1
  ortho : ⟪e,v⟫ = 0
  tangent : ∀ i, 2*⟪e,x-p i⟫ = a * dist x (p i)^2
  bend : ∀ i, 1+2*⟪v,x-p i⟫ = b * dist x (p i)^2
  positive : a^2 < 4*(b+‖v‖^2)

def H (v : Space) (t : ℝ) := 1+‖v‖^2*t^2

def N (v : Space) (a b t : ℝ) := 1+a*t+(b+‖v‖^2)*t^2

def scale (v : Space) (a b t : ℝ) := Real.sqrt (N v a b t / H v t)

def step (e v : Space) (t : ℝ) := (H v t)⁻¹ • (t • e + t^2 • v)

def point (x e v : Space) (t : ℝ) := x + step e v t

def axial (v : Space) (t : ℝ) := t / H v t

theorem Hpos (v : Space) (t : ℝ) : 0 < H v t := by unfold H; positivity

theorem Npos (h : Frame p x e v a b) (t : ℝ) : 0 < N v a b t := by
  let B := b+‖v‖^2
  have hi : a^2 < 4*B := h.positive
  have pos : 0 < B := by linarith [sq_nonneg a]
  have eq : 4*B*N v a b t = (a+2*B*t)^2+(4*B-a^2) := by unfold B N; ring
  have positive : 0 < 4*B*N v a b t := by
    rw [eq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hi)
  exact pos_of_mul_pos_right positive (by positivity)

theorem off (h : Frame p x e v a b) (i : Fin n) : x ≠ p i := by
  intro eq
  have bad := h.bend i
  simp [eq] at bad

theorem pos (h : Frame p x e v a b) (t : ℝ) : 0 < scale v a b t :=
  Real.sqrt_pos.mpr (div_pos (Npos h t) (Hpos v t))

theorem square (h : Frame p x e v a b) (t : ℝ) :
    scale v a b t ^ 2 = N v a b t / H v t :=
  Real.sq_sqrt (div_pos (Npos h t) (Hpos v t)).le

theorem height (h : Frame p x e v a b) (t : ℝ) :
    BranchChart.height x e (point x e v t) = axial v t := by
  simp only [BranchChart.height,point,step,add_sub_cancel_left,real_inner_smul_right,
    inner_add_right,h.ortho,real_inner_self_eq_norm_sq,h.unit,axial]
  ring

theorem step_sq (h : Frame p x e v a b) (t : ℝ) : ‖step e v t‖^2 = t^2 / H v t := by
  rw [step,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,h.ortho,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,h.unit]
  have hp := Hpos v t
  field_simp
  unfold H
  ring

theorem scaled (h : Frame p x e v a b) (i : Fin n) (t : ℝ) :
    dist (point x e v t) (p i) = dist x (p i) * scale v a b t := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (pos h t).le)).mp
  rw [dist_eq_norm,point,add_sub_right_comm,norm_add_sq_real,step_sq h,← dist_eq_norm,
    real_inner_comm,step,real_inner_smul_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,mul_pow,square h]
  have hp := Hpos v t
  field_simp
  unfold H N
  linear_combination t * h.tangent i + t^2 * h.bend i

theorem away (h : Frame p x e v a b) (t : ℝ) (i : Fin n) :
    point x e v t ≠ p i := by
  rw [← dist_pos,scaled h]
  exact mul_pos (dist_pos.mpr (off h i)) (pos h t)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcFrame
