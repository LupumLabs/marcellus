import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # A single signed source in inverse-distance coordinates

This local calculation keeps the derivative and edge formulas of `Support/Wall.lean` from
round three. The gated library handles a wall via embedded directions in three dimensions.
Here signed coefficients need only give a positive radicand in an open chart, with no real
wall or embedding required. The source certificate itself is imported from the library.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Wall

open Real

variable (la lb lc : ℝ)

/-- the squared distance to the wall source, in the chart -/
noncomputable def L (ua ub : ℝ) : ℝ := la * (ua⁻¹) ^ 2 + lb * (ub⁻¹) ^ 2 + lc

/-- the potential of the wall source, in the chart -/
noncomputable def phi (ua ub : ℝ) : ℝ := (Real.sqrt (L la lb lc ua ub))⁻¹

theorem phi_sq_mul {ua ub : ℝ} (hL : 0 < L la lb lc ua ub) :
    phi la lb lc ua ub ^ 2 * L la lb lc ua ub = 1 := by
  unfold phi
  rw [inv_pow, Real.sq_sqrt hL.le, inv_mul_cancel₀ hL.ne']

theorem hasDerivAt_L_a {ua : ℝ} (ub : ℝ) (ha : ua ≠ 0) :
    HasDerivAt (fun u => L la lb lc u ub) (-2 * la * (ua⁻¹) ^ 3) ua := by
  have h := ((((hasDerivAt_inv ha).fun_pow 2).const_mul la).add_const
    (lb * (ub⁻¹) ^ 2)).add_const lc
  unfold L
  exact h.congr_deriv (by norm_num; field_simp)

theorem hasDerivAt_L_b (ua : ℝ) {ub : ℝ} (hb : ub ≠ 0) :
    HasDerivAt (fun v => L la lb lc ua v) (-2 * lb * (ub⁻¹) ^ 3) ub := by
  have h := ((((hasDerivAt_inv hb).fun_pow 2).const_mul lb).const_add
    (la * (ua⁻¹) ^ 2)).add_const lc
  unfold L
  exact h.congr_deriv (by norm_num; field_simp)

/-- `∂φ/∂u_a = λ_a u_a⁻³ l^(-3/2)` -/
theorem hasDerivAt_phi_a {ua ub : ℝ} (ha : ua ≠ 0) (hL : 0 < L la lb lc ua ub) :
    HasDerivAt (fun u => phi la lb lc u ub) (la * (ua⁻¹) ^ 3 * phi la lb lc ua ub ^ 3) ua := by
  have hs : Real.sqrt (L la lb lc ua ub) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have h := ((hasDerivAt_L_a la lb lc ub ha).sqrt hL.ne').inv hs
  unfold phi
  exact h.congr_deriv (by norm_num; field_simp)

/-- `∂φ/∂u_b = λ_b u_b⁻³ l^(-3/2)` -/
theorem hasDerivAt_phi_b {ua ub : ℝ} (hb : ub ≠ 0) (hL : 0 < L la lb lc ua ub) :
    HasDerivAt (fun v => phi la lb lc ua v) (lb * (ub⁻¹) ^ 3 * phi la lb lc ua ub ^ 3) ub := by
  have hs : Real.sqrt (L la lb lc ua ub) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have h := ((hasDerivAt_L_b la lb lc ua hb).sqrt hL.ne').inv hs
  unfold phi
  exact h.congr_deriv (by norm_num; field_simp)

/-- `∂²φ/∂u_b∂u_a = 3 λ_a λ_b u_a⁻³ u_b⁻³ l^(-5/2)`: the derivative in `u_b` of the formula for
`∂φ/∂u_a` -/
theorem hasDerivAt_phi_ab {ua ub : ℝ} (hb : ub ≠ 0) (hL : 0 < L la lb lc ua ub) :
    HasDerivAt (fun v => la * (ua⁻¹) ^ 3 * phi la lb lc ua v ^ 3)
      (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * phi la lb lc ua ub ^ 5) ub := by
  have h := ((hasDerivAt_phi_b la lb lc hb hL).fun_pow 3).const_mul (la * (ua⁻¹) ^ 3)
  exact h.congr_deriv (by norm_num; ring)

/-- `∂²φ/∂u_a² = -3 λ_a u_a⁻⁴ l^(-3/2) + 3 λ_a² u_a⁻⁶ l^(-5/2)` -/
theorem hasDerivAt_phi_aa {ua ub : ℝ} (ha : ua ≠ 0) (hL : 0 < L la lb lc ua ub) :
    HasDerivAt (fun u => la * (u⁻¹) ^ 3 * phi la lb lc u ub ^ 3)
      (-3 * la * (ua⁻¹) ^ 4 * phi la lb lc ua ub ^ 3
        + 3 * la ^ 2 * (ua⁻¹) ^ 6 * phi la lb lc ua ub ^ 5) ua := by
  have h1 := ((hasDerivAt_inv ha).fun_pow 3).const_mul la
  have h := h1.mul ((hasDerivAt_phi_a la lb lc ha hL).fun_pow 3)
  exact h.congr_deriv (by norm_num; field_simp)

/-- the algebra of 3.2: `ra = 1/u_a`, `rb = 1/u_b`, `p = l^(-1/2)` -/
theorem W_ab_alg (ua ub ra rb p : ℝ) (hA : ua * ra = 1) (hB : ub * rb = 1) :
    ua * ub * (3 * la * lb * ra ^ 3 * rb ^ 3 * p ^ 5) / 3
      = (la * ra ^ 2) * (lb * rb ^ 2) * p ^ 5 := by
  linear_combination la * lb * ra ^ 2 * rb ^ 2 * p ^ 5 * (ub * rb * hA + hB)

theorem W_ac_alg (ua ub ra rb p : ℝ) (hA : ua * ra = 1) (hB : ub * rb = 1)
    (key : p ^ 2 * (la * ra ^ 2 + lb * rb ^ 2 + lc) = 1) :
    -(ua * (ua * (-3 * la * ra ^ 4 * p ^ 3 + 3 * la ^ 2 * ra ^ 6 * p ^ 5)
        + ub * (3 * la * lb * ra ^ 3 * rb ^ 3 * p ^ 5))) / 3 = (la * ra ^ 2) * lc * p ^ 5 := by
  linear_combination ((la * ra ^ 2 * p ^ 3 - la ^ 2 * ra ^ 4 * p ^ 5) * (ua * ra + 1)
      - la * lb * ra ^ 2 * rb ^ 2 * p ^ 5 * (ub * rb)) * hA
    - la * lb * ra ^ 2 * rb ^ 2 * p ^ 5 * hB - la * ra ^ 2 * p ^ 3 * key

theorem euler_alg (ua ub ra rb p : ℝ) (hA : ua * ra = 1) (hB : ub * rb = 1)
    (key : p ^ 2 * (la * ra ^ 2 + lb * rb ^ 2 + lc) = 1) :
    p - ua * (la * ra ^ 3 * p ^ 3) - ub * (lb * rb ^ 3 * p ^ 3) = lc * p ^ 3 := by
  linear_combination (-p) * key - la * ra ^ 2 * p ^ 3 * hA - lb * rb ^ 2 * p ^ 3 * hB

/-- **3.2, edge `ab`**: `u_a u_b φ_ab / 3 = c_a c_b l^(-5/2)` -/
theorem W_ab {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0) :
    ua * ub * (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * phi la lb lc ua ub ^ 5) / 3
      = (la * (ua⁻¹) ^ 2) * (lb * (ub⁻¹) ^ 2) * phi la lb lc ua ub ^ 5 :=
  W_ab_alg la lb ua ub _ _ _ (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb)

/-- **3.2, edge `ac`**: `-u_a (u_a φ_aa + u_b φ_ab) / 3 = c_a c_c l^(-5/2)` -/
theorem W_ac {ua ub : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0) (hL : 0 < L la lb lc ua ub) :
    -(ua * (ua * (-3 * la * (ua⁻¹) ^ 4 * phi la lb lc ua ub ^ 3
          + 3 * la ^ 2 * (ua⁻¹) ^ 6 * phi la lb lc ua ub ^ 5)
        + ub * (3 * la * lb * (ua⁻¹) ^ 3 * (ub⁻¹) ^ 3 * phi la lb lc ua ub ^ 5))) / 3
      = (la * (ua⁻¹) ^ 2) * lc * phi la lb lc ua ub ^ 5 :=
  W_ac_alg la lb lc ua ub _ _ _ (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb) (phi_sq_mul la lb lc hL)

/-- **3.2**: `φ - u·∇φ = λ_c l^(-3/2)`, hence
`D_ω(x₁ → x₂) = l₁^(-3/2) (c_a ρ_a + c_b ρ_b + c_c) - l₂^(-1/2)` -/
theorem defect_formula {ua ub ua' ub' : ℝ} (ha : ua ≠ 0) (hb : ub ≠ 0)
    (hL : 0 < L la lb lc ua ub) :
    phi la lb lc ua ub
        + la * (ua⁻¹) ^ 3 * phi la lb lc ua ub ^ 3 * (ua' - ua)
        + lb * (ub⁻¹) ^ 3 * phi la lb lc ua ub ^ 3 * (ub' - ub)
        - phi la lb lc ua' ub'
      = phi la lb lc ua ub ^ 3
          * ((la * (ua⁻¹) ^ 2) * (ua' / ua) + (lb * (ub⁻¹) ^ 2) * (ub' / ub) + lc)
        - phi la lb lc ua' ub' := by
  have e := euler_alg la lb lc ua ub _ _ _ (mul_inv_cancel₀ ha) (mul_inv_cancel₀ hb)
    (phi_sq_mul la lb lc hL)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination e

end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Wall
