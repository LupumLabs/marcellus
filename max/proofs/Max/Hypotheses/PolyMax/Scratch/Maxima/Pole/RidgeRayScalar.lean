import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisScalar

/-! # The normalized ray field of a source at arbitrary horizontal offset

Let y be height on the perpendicular bisector of the marks, a the squared
half-distance of the marks, z the source height and B its squared horizontal
offset. The vertical field divided by y/(a+y²)^(3/2) is W. In the parameter
s = 1/(a+y²), J is minus twice its first derivative. The sign of the second
derivative reduces to a sum of squares for every source with z ≤ 0.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayScalar

set_option autoImplicit false
noncomputable section

variable {a B z y : ℝ}

/-- Squared source distance divided by squared marked distance. -/
def D (a B z y : ℝ) := (B + (y - z) ^ 2) / (a + y ^ 2)

/-- Vertical displacement divided by height. -/
def L (z y : ℝ) := 1 - z / y

/-- Derivative of D in the inverse squared marked radius. -/
def P (a B z y : ℝ) := B + (y - z) ^ 2 - (a + y ^ 2) * L z y

/-- A positive multiple of the distance ratio. -/
def U (a B z y : ℝ) := (a + y ^ 2) ^ 2 * D a B z y / y ^ 2

/-- Normalized vertical field of a unit charge. -/
def W (a B z y : ℝ) := L z y / (D a B z y * Real.sqrt (D a B z y))

/-- Numerator of the scaled slope J. -/
def N (a B z y : ℝ) := 3 * L z y * P a B z y + z / y * U a B z y

/-- The derivative of W with respect to height multiplied by (a+y²)²/y. -/
def J (a B z y : ℝ) := N a B z y / (D a B z y ^ 2 * Real.sqrt (D a B z y))

/-- Quadratic form in the distance and its derivative. -/
def form (a y p u : ℝ) := 15 * p ^ 2 - 9 * p * u + (2 + a / (a + y ^ 2)) * u ^ 2

/-- Curvature numerator. The second term is nonnegative for every far site. -/
def curve (a B z y : ℝ) :=
  15 * P a B z y ^ 2 - z / y * form a y (P a B z y) (U a B z y)

private theorem hD (ha : 0 < a) (hy : 0 < y) (B z : ℝ) :
    HasDerivAt (D a B z) (-2 * y * P a B z y / (a + y ^ 2) ^ 2) y := by
  have h := hasDerivAt_id' y
  convert! (((h.sub_const z).fun_pow 2).const_add B).fun_div ((h.fun_pow 2).const_add a)
    (show a + y ^ 2 ≠ 0 by positivity) using 1
  norm_num [P, L]
  field_simp
  ring

private theorem hL (hy : 0 < y) (z : ℝ) :
    HasDerivAt (L z) (z / y ^ 2) y := by
  convert! ((hasDerivAt_const y z).fun_div (hasDerivAt_id' y) hy.ne').const_sub 1 using 1
  ring

private theorem hP (hy : 0 < y) (a B z : ℝ) :
    HasDerivAt (P a B z) (-(a + y ^ 2) * z / y ^ 2) y := by
  have h := hasDerivAt_id' y
  convert! (((h.sub_const z).fun_pow 2).const_add B).fun_sub
    (((h.fun_pow 2).const_add a).fun_mul (hL hy z)) using 1
  norm_num [L]
  field_simp
  ring

private theorem hU (ha : 0 < a) (hy : 0 < y) (B z : ℝ) :
    HasDerivAt (U a B z)
      (((4 * y ^ 2 / (a + y ^ 2) - 2) * U a B z y - 2 * P a B z y) / y) y := by
  have sq := (hasDerivAt_id' y).fun_pow 2
  have hr : 0 < a + y ^ 2 := by positivity
  convert! ((((sq.const_add a).fun_pow 2).fun_mul (hD ha hy B z)).fun_div sq
    (pow_ne_zero 2 hy.ne')) using 1
  norm_num [U]
  field_simp
  ring

private theorem hN (ha : 0 < a) (hy : 0 < y) (B z : ℝ) :
    HasDerivAt (N a B z)
      (z / y ^ 2 * (4 * P a B z y - (2 + a / (a + y ^ 2)) * U a B z y)) y := by
  have hr : 0 < a + y ^ 2 := by positivity
  have hz := (hasDerivAt_const y z).fun_div (hasDerivAt_id' y) hy.ne'
  convert! (((hL hy z).const_mul 3).fun_mul (hP hy a B z)).fun_add
    (hz.fun_mul (hU ha hy B z)) using 1
  unfold P U D
  field_simp
  ring

/-- First derivative in height. The scaling factor is common to all sources. -/
theorem hW (ha : 0 < a) (hy : 0 < y) (hd : 0 < D a B z y) :
    HasDerivAt (W a B z) (y / (a + y ^ 2) ^ 2 * J a B z y) y := by
  have hr : 0 < a + y ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hd
  have d := hD ha hy B z
  convert! (hL hy z).fun_div (d.fun_mul (d.sqrt hd.ne')) (mul_pos hd hs).ne' using 1
  unfold J N U
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

/-- The second derivative test after removal of the positive scaling factors. -/
theorem hJ (ha : 0 < a) (hy : 0 < y) (hd : 0 < D a B z y) :
    HasDerivAt (J a B z)
      (y * curve a B z y / ((a + y ^ 2) ^ 2 * D a B z y ^ 3 * Real.sqrt (D a B z y))) y := by
  have hr : 0 < a + y ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hd
  have d := hD ha hy B z
  convert! (hN ha hy B z).fun_div ((d.fun_pow 2).fun_mul (d.sqrt hd.ne'))
    (mul_pos (pow_pos hd 2) hs).ne' using 1
  norm_num [N, curve, form, U, L]
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

/-- A sum of squares proves the required sign for a source in the closed far half-plane. -/
theorem curve_nonneg (ha : 0 < a) (hy : 0 < y) (hz : z ≤ 0) (B : ℝ) :
    0 ≤ curve a B z y := by
  have bound (p u : ℝ) : 0 ≤ form a y p u := by
    rw [show form a y p u = (3 * (10 * p - 3 * u) ^ 2 + 13 * u ^ 2) / 20 +
        a / (a + y ^ 2) * u ^ 2 by unfold form; ring]
    positivity
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hz hy.le) (bound _ _)).trans (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayScalar
