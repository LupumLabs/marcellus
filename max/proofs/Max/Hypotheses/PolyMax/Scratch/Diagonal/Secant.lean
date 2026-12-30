import Max.Hypotheses.PolyMax.Challenge.Differential
import Mathlib.LinearAlgebra.Determinant

/-! # A symmetric secant of the physical Coulomb field

For displacements a and b, take the mean inverse cube times the identity
and subtract a multiple of the outer product of a + b. The coefficient
uses the sum of the radii, so equal radii cause no exceptional case.
At coinciding observations we recover the true field derivative.

This inquiry seeks rank bounds for the determinant kernel on regular roots.
The root identity is exact. Compressing the resulting mixed denominators
to subexponential separation rank remains a separate problem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Secant

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mean (r s : ℝ) := (1/r^3 + 1/s^3)/2

def slope (r s : ℝ) := (r^2+r*s+s^2)/(2*(r+s)*r^3*s^3)

/-- The summand before multiplication by the signed strength. -/
def atom (a b : V) : V →L[ℝ] V :=
  mean ‖a‖ ‖b‖ • ContinuousLinearMap.id ℝ V -
    slope ‖a‖ ‖b‖ • (innerSL ℝ (a+b)).smulRight (a+b)

theorem exchange (a b : V) : atom a b = atom b a := by
  have hm : mean ‖a‖ ‖b‖ = mean ‖b‖ ‖a‖ := by unfold mean; ring
  have hs : slope ‖a‖ ‖b‖ = slope ‖b‖ ‖a‖ := by unfold slope; ring
  rw [atom,atom,hm,hs,add_comm a b]

theorem action (a b u : V) :
    atom a b u = mean ‖a‖ ‖b‖ • u - (slope ‖a‖ ‖b‖ * ⟪a+b,u⟫) • (a+b) := by
  simp [atom,smul_smul,inner_add_left]

theorem quotient {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    slope r s * (r^2-s^2) = (1/s^3 - 1/r^3)/2 := by
  unfold slope
  field_simp
  ring

theorem difference {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    atom a b (a-b) = (1/‖a‖^3) • a - (1/‖b‖^3) • b := by
  have dot : ⟪a+b,a-b⟫ = ‖a‖^2 - ‖b‖^2 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm a b,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  rw [action,dot,quotient (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb),mean]
  module

theorem diagonal {a : V} (ha : a ≠ 0) (u : V) :
    atom a a u = (1/‖a‖^3) • u - (3/‖a‖^5 * ⟪a,u⟫) • a := by
  have hr := norm_pos_iff.mpr ha
  have m : mean ‖a‖ ‖a‖ = 1/‖a‖^3 := by unfold mean; ring
  have s : slope ‖a‖ ‖a‖ = (3/‖a‖^5)/4 := by unfold slope; field_simp; ring
  rw [action,m,s,inner_add_left]
  module

variable [Fintype ι] {p : ι → V} {q : ι → ℝ} {x y : V}

/-- The symmetric two-point linear map for the total signed field. -/
def B (p : ι → V) (q : ι → ℝ) (x y : V) : V →L[ℝ] V :=
  ∑ i, q i • atom (x - p i) (y - p i)

theorem symmetric (p : ι → V) (q : ι → ℝ) (x y : V) : B p q x y = B p q y x := by
  unfold B
  exact Finset.sum_congr rfl fun i _ => congrArg (q i • ·) (exchange _ _)

theorem secant (hx : ∀ i, x ≠ p i) (hy : ∀ i, y ≠ p i) (q : ι → ℝ) :
    B p q x y (x-y) = field p q x - field p q y := by
  rw [B,sum_apply,field,field,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := difference (sub_ne_zero.mpr (hx i)) (sub_ne_zero.mpr (hy i))
  rw [sub_sub_sub_cancel_right] at h
  simp only [smul_apply,h,weight,dist_eq_norm,smul_sub,smul_smul,
    mul_one_div]

theorem derivative (hx : ∀ i, x ≠ p i) (q : ι → ℝ) :
    B p q x x = fderiv ℝ (field p q) x := by
  rw [fderiv_field hx]
  ext u
  rw [B,sum_apply,jacobian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,diagonal (sub_ne_zero.mpr (hx i)),smul_sub,smul_smul,
    smul_smul,dist_eq_norm]
  module

variable [FiniteDimensional ℝ V]

theorem singular (hx : Equilibrium p q x) (hy : Equilibrium p q y) (ne : x ≠ y) :
    (B p q x y).det = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro bot
  have eq : B p q x y (x-y) = 0 := by rw [secant hx.1 hy.1,hx.2,hy.2,sub_self]
  apply sub_ne_zero.mpr ne
  exact LinearMap.ker_eq_bot.mp bot (eq.trans (map_zero _).symm)

theorem regular (h : Nondegenerate p q x) :
    (B p q x x).det ≠ 0 := by
  rw [derivative h.1.1]
  exact fun eq => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp eq)
    (LinearMap.ker_eq_bot.mpr h.2.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Secant
