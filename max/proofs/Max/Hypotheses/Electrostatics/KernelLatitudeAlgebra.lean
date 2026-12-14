import Max.Hypotheses.Electrostatics.SpherePolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The first four Legendre moments of two latitudes -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude

set_option autoImplicit false

private theorem obstruction {q c R : ℝ} (hq : 0 < q)
    (h₂ : q * (3*c^2-1) + (3*(-q*c)^2-R) = 0)
    (h₃ : q * (5*c^3-3*c) + (5*(-q*c)^3-3*R*(-q*c)) = 0)
    (h₄ : q * (35*c^4-30*c^2+3) + (35*(-q*c)^4-30*R*(-q*c)^2+3*R^2) = 0)
    (hR : 0 < R) : False := by
  have hc : c ≠ 0 := by
    intro h
    rw [h] at h₂
    linarith
  have e₃ : 5*(1-q^2)*c^2 - 3*(1-R) = 0 := by
    apply (mul_eq_zero.mp (show q*c * _ = 0 by linear_combination h₃)).resolve_left
    exact mul_ne_zero hq.ne' hc
  have e : (4*q+5)*c^2-3 = 0 := by
    apply (mul_eq_zero.mp (show (1+q) * _ = 0 by linear_combination e₃ + 3*h₂)).resolve_left
    positivity
  have er : R = q*(3*(q+1)*c^2-1) := by linear_combination -h₂
  rw [er] at h₄
  have bad : 12*q*(q+1)*(5*q^2+11*q+5) = 0 := by
    linear_combination
      q*((35+35*q^3-90*q^2*(q+1)+27*q*(q+1)^2)*((4*q+5)*c^2+3) +
        (-30+30*q^2-18*q*(q+1))*(4*q+5))*e - (4*q+5)^2*h₄
  exact (by positivity : 0 < 12*q*(q+1)*(5*q^2+11*q+5)).ne' bad

/-- No angular assumptions or bounds on the two heights are needed. -/
theorem incompatible {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (mass : 0 < a+b)
    (hr : 0 < r)
    (h₁ : a*c + r*(b*d) = 0)
    (h₂ : a*(3*c^2-1) + r^2*(b*(3*d^2-1)) = 0)
    (h₃ : a*(5*c^3-3*c) + r^3*(b*(5*d^3-3*d)) = 0)
    (h₄ : a*(35*c^4-30*c^2+3) + r^4*(b*(35*d^4-30*d^2+3)) = 0) : False := by
  rcases ha.eq_or_lt with z | ha'
  · subst a
    have hb' : 0 < b := by simpa using mass
    have hd : d = 0 := by simpa [hr.ne', hb'.ne'] using h₁
    simp [hd, hr.ne', hb'.ne'] at h₂
  rcases hb.eq_or_lt with z | hb'
  · subst b
    have hc : c = 0 := by simpa [ha'.ne'] using h₁
    simp [hc, ha'.ne'] at h₂
  have eq : -(a/b)*c = r*d := by
    field_simp
    linear_combination -h₁
  apply obstruction (q := a/b) (c := c) (R := r^2) (by positivity) _ _ _ (by positivity)
  · rw [eq]
    field_simp
    linear_combination h₂
  · rw [eq]
    field_simp
    linear_combination h₃
  · rw [eq]
    field_simp
    linear_combination h₄

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude
