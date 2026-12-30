import Max.Hypotheses.PolyMax.Angular.Homogeneous
import Max.Hypotheses.PolyMax.Angular.Interpolation

/-! # Rotation with the common denominator cleared

A real rational rotation of the frame is polynomial of degree two after
clearing its denominator. At the complex parameter i the third axis
vanishes and the two remaining axes collapse to a single null line.
-/

namespace Max.Hypotheses.PolyMax.Angular.Frame

open Complex Polynomial
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable (F : Frame)

private theorem rotate_norm (a b : ℝ) (h : a^2 + b^2 = 1) :
    ‖a • F.u + b • F.v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm F.u F.v,F.uv,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    F.nu,F.nv]
  nlinarith

def rotate (a b : ℝ) (h : a^2 + b^2 = 1) : Frame where
  u := a • F.u + b • F.v
  v := (-b) • F.u + a • F.v
  w := F.w
  nu := F.rotate_norm a b h
  nv := F.rotate_norm (-b) a (by nlinarith)
  nw := F.nw
  uv := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm F.u F.v,F.uv,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      F.nu,F.nv]
    ring
  uw := by simp [inner_add_left,real_inner_smul_left,F.uw,F.vw]
  vw := by simp [inner_add_left,real_inner_smul_left,F.uw,F.vw]

def turn (s : ℝ) := F.rotate ((1-s^2)/(1+s^2)) (2*s/(1+s^2)) (by
  have h : 0 < 1 + s^2 := by positivity
  field_simp
  ring)

def linearTerm (ζ : ℂ) (y : Space) :=
  2 * ((⟪F.v,y⟫ : ℂ) - I * ζ.re * (⟪F.u,y⟫ : ℂ))

def quadTerm (ζ : ℂ) (y : Space) :=
  -(⟪F.u,y⟫ : ℂ) + I * (-(ζ.re : ℂ) * (⟪F.v,y⟫ : ℂ) + ζ.im * (⟪F.w,y⟫ : ℂ))

def curve (s ζ : ℂ) (y : Space) :=
  F.proj ζ y + F.linearTerm ζ y * s + F.quadTerm ζ y * s^2

theorem curve_real (s : ℝ) (ζ : ℂ) :
    F.curve s ζ = fun y => ((1+s^2 : ℝ) : ℂ) * (F.turn s).proj ζ y := by
  funext y
  rw [curve, proj_apply, proj_apply, linearTerm,quadTerm]
  simp only [turn,rotate,inner_add_left,real_inner_smul_left]
  have ne : ((1+s^2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  push_cast at ne ⊢
  field_simp
  ring

theorem curve_I (z : NullDirection) (hu : F.u = z.u) (hv : F.v = z.v) (ζ : ℂ) :
    F.curve I ζ = fun y => 2 * (1 + (ζ.re : ℂ)) * z.coord y := by
  funext y
  rw [curve,proj_apply,linearTerm,quadTerm,hu,hv,z.coord_apply]
  linear_combination (-(⟪z.u,y⟫ : ℂ) + I * (-(ζ.re : ℂ) * (⟪z.v,y⟫ : ℂ) +
    ζ.im * (⟪F.w,y⟫ : ℂ)) - 2 * ζ.re * (⟪z.u,y⟫ : ℂ)) * Complex.I_sq

def curvePoly (ζ : ℂ) (y : Space) : ℂ[X] :=
  C (F.proj ζ y) + C (F.linearTerm ζ y) * X + C (F.quadTerm ζ y) * X^2

theorem curve_degree (ζ : ℂ) (y : Space) : (F.curvePoly ζ y).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · exact (natDegree_C_mul_le ..).trans (by simp)

theorem eval_curve (ζ s : ℂ) (y : Space) :
    (F.curvePoly ζ y).eval s = F.curve s ζ y := by
  simp [curvePoly,curve]

end
end Max.Hypotheses.PolyMax.Angular.Frame
