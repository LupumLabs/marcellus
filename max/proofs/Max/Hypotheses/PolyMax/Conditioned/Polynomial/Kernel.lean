import Max.Hypotheses.PolyMax.Conditioned.Polynomial.Degree
import Max.Hypotheses.PolyMax.Packing.Charts.Geometry

/-! # A single multiplier on a distance chart

A near source has a moving denominator. A far source has a constant
one. An extra radial power makes the cleared identity hold at the
chart center too, where the reciprocal in Lean evaluates to zero.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Parabolic

set_option autoImplicit false
noncomputable section

variable {n m : ℕ}

def kernel (c : Chart Space) (P : Polynomial ℝ) (a y : Space) : ℝ :=
  P.eval ((dist y a / c.scaleAt a y)^2) / c.scaleAt a y ^ 3

def multiplier (c : Chart Space) (m : ℕ) (y : Space) := dist y c.center ^ (2*m + 4)

private theorem monomial (d t : ℝ) {j : ℕ} (le : j ≤ m) :
    t^(2*m+4) * ((d / t)^2)^j / t^3 = (d^2)^j * t^(2*(m-j)+1) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [div_pow,div_pow,← mul_div_assoc,← div_mul_eq_div_div, ← pow_mul t, ← pow_add,
    div_eq_iff (pow_ne_zero _ ht)]
  rw [mul_assoc, ← pow_add, show 2*(m-j)+1+(2*j+3) = 2*m+4 by omega]
  ring

private theorem summand (c : Chart Space) (a : Space) {j : ℕ} (le : j ≤ m) :
    Degree (8*m+8) (fun z =>
      let y := point c.center z
      multiplier c m y * ((dist y a / c.scaleAt a y)^2)^j / c.scaleAt a y^3) := by
  by_cases near : dist c.center a ≤ c.radius
  · simp only [Chart.scaleAt, if_pos near, multiplier, monomial _ _ le]
    exact (((Degree.dist_sq c.center a).pow j).mul
      ((Degree.radial c.center).pow (2*(m-j)+1))).mono (by omega)
  · simp only [Chart.scaleAt, if_neg near, multiplier]
    set R := dist c.center a
    exact ((((Degree.radial c.center).pow (2*m+4)).mul
      (((Degree.dist_sq c.center a).mul (Degree.const (R^2)⁻¹)).pow j)).mul
        (Degree.const (R^3)⁻¹)).mono (show (2*m+4)*2 + j*(4+0) + 0 ≤ 8*m+8 by omega) |>.congr
      fun z => by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]

theorem degree_kernel (c : Chart Space) (P : Polynomial ℝ) (deg : P.natDegree ≤ m)
    (a : Space) : Degree (8*m+8) (fun z =>
      multiplier c m (point c.center z) * kernel c P a (point c.center z)) := by
  let f (j : ℕ) (z : Parameter) :=
    let y := point c.center z
    P.coeff j * (multiplier c m y * ((dist y a / c.scaleAt a y)^2)^j / c.scaleAt a y^3)
  have h : Degree (8*m+8) (fun z => ∑ j ∈ Finset.range (m+1), f j z) :=
    Degree.sum (g := f) _ fun j hj =>
      (summand c a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).scale (P.coeff j)
  refine h.congr fun z => ?_
  rw [kernel, Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr deg), Finset.sum_div,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [f]
  ring

end
end Max.Hypotheses.PolyMax.Conditioned
