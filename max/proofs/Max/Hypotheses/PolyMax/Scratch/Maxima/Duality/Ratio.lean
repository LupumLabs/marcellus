import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # A scalar supporting inequality for two prescribed source distances

Write u = r/s for the ratio of the two distances and D for the squared distance
between the observations. The function T(u) relates s²−r² to 1−u³. A square, a
scalar tangent to 1/(1+√(1+t)) and concavity of T in u³ give an affine lower
bound in u³. At a prescribed ratio v < 1, W = D/(s²−r²) > 1 ensures contact.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Ratio

set_option autoImplicit false
noncomputable section

/-- The positive ratio converting a squared-distance difference to an inverse-cube
difference. The formula remains finite at equal distances. -/
def T (u : ℝ) : ℝ := u ^ 3 + u ^ 2 / (1 + u)

/-- Slope of T with respect to the cubed argument. -/
def rate (v : ℝ) : ℝ := 1 + (2 + v) / (3 * v * (1 + v) ^ 2)

/-- Coefficient of the additional directional square. -/
def gamma (v W : ℝ) : ℝ := T v / (W ^ 2 - 1)

/-- Positive magnitude of the slope of the composed reciprocal expression. -/
def steep (v W : ℝ) : ℝ := rate v / (2 * gamma v W * W * (1 + W) ^ 2)

/-- First trace correction. -/
def alpha (D v W : ℝ) : ℝ :=
  -2 * D * (1 / (1 + W) + (1 - v ^ 3) * steep v W * v ^ 3)

/-- Second trace correction. -/
def beta (D v W : ℝ) : ℝ := 2 * D * (1 / (1 + W) + (1 - v ^ 3) * steep v W)

/-- Signed value of the tested atom after multiplication by r³. -/
def value (D v W r s : ℝ) : ℝ :=
  (s ^ 2 - r ^ 2) * (1 - (r / s) ^ 3) + gamma v W * (s ^ 2 - r ^ 2 - D) ^ 2 / r ^ 2 +
    alpha D v W + beta D v W * (r / s) ^ 3

variable {r s u v W w D : ℝ}

theorem T_pos (hu : 0 < u) : 0 < T u := by unfold T; positivity

theorem gamma_pos (hv : 0 < v) (hW : 1 < W) : 0 < gamma v W :=
  div_pos (T_pos hv) (sub_pos.mpr (one_lt_pow₀ hW (by decide)))

theorem steep_pos (hv : 0 < v) (hW : 1 < W) : 0 < steep v W := by
  have := gamma_pos hv hW
  have hw : 0 < W := by linarith
  unfold steep rate
  positivity

theorem beta_pos (hD : 0 < D) (hv : 0 < v) (v1 : v < 1) (hW : 1 < W) :
    0 < beta D v W := by
  have := steep_pos hv hW
  have m := sub_pos.mpr (pow_lt_one₀ hv.le v1 (by decide : 3 ≠ 0))
  have hw : 0 < W := by linarith
  unfold beta
  positivity

/-- No division by s−r is needed. -/
theorem convert_ratio (hr : 0 < r) (hs : 0 < s) :
    T (r / s) * (s ^ 2 - r ^ 2) = (1 - (r / s) ^ 3) * r ^ 2 := by
  unfold T
  field_simp
  ring

/-- T is below each tangent when the independent variable is u³. -/
theorem concave (hu : 0 < u) (hv : 0 < v) :
    T u ≤ T v + rate v * (u ^ 3 - v ^ 3) := by
  have eq : T v + rate v * (u ^ 3 - v ^ 3) - T u =
      (u - v) ^ 2 * (u ^ 2 * v + 2 * u ^ 2 + 2 * u * v ^ 2 + 5 * u * v +
        2 * u + 2 * v ^ 2 + v) / (3 * v * (1 + u) * (1 + v) ^ 2) := by
    unfold T rate
    field_simp
    ring
  rw [← sub_nonneg, eq]
  positivity

/-- Scalar tangent to the decreasing reciprocal. -/
private theorem inverse (hw : 0 < w) (hW : 0 < W) :
    1 / (1 + W) - (w ^ 2 - W ^ 2) / (2 * W * (1 + W) ^ 2) ≤ 1 / (1 + w) := by
  have eq : 1 / (1 + w) - (1 / (1 + W) -
      (w ^ 2 - W ^ 2) / (2 * W * (1 + W) ^ 2)) =
      (w - W) ^ 2 * (1 + w + 2 * W) / (2 * W * (1 + w) * (1 + W) ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg, eq]
  positivity

theorem contact (v : ℝ) (hW : 1 < W) : gamma v W * (W ^ 2 - 1) = T v :=
  div_mul_cancel₀ _ (sub_pos.mpr (one_lt_pow₀ hW (by decide : 2 ≠ 0))).ne'

private theorem tangent (hu : 0 < u) (hv : 0 < v) (hW : 1 < W)
    (hw : 0 < w) (he : gamma v W * (w ^ 2 - 1) = T u) :
    1 / (1 + W) - steep v W * (u ^ 3 - v ^ 3) ≤ 1 / (1 + w) := by
  have h := concave hu hv
  have hs : gamma v W * (w ^ 2 - W ^ 2) ≤ rate v * (u ^ 3 - v ^ 3) := by
    linarith only [h, he, contact v hW]
  have gp := gamma_pos hv hW
  have wp : 0 < W := by linarith
  refine le_trans (sub_le_sub_left ?_ _) (inverse hw wp)
  unfold steep
  field_simp
  simpa only [mul_comm (gamma v W)] using hs

/-- The directional square and the radial product give a sharp lower bound. -/
private theorem square (hr : 0 < r) (hs : 0 < s) (hw : 0 < w) (D : ℝ)
    (he : gamma v W * (w ^ 2 - 1) = T (r / s)) :
    (s ^ 2 - r ^ 2) * (1 - (r / s) ^ 3) + gamma v W * (s ^ 2 - r ^ 2 - D) ^ 2 / r ^ 2 =
      2 * D * (1 - (r / s) ^ 3) / (1 + w) +
        gamma v W * (w * (s ^ 2 - r ^ 2) - D) ^ 2 / r ^ 2 := by
  have h : 1 - (r / s) ^ 3 = gamma v W * (w ^ 2 - 1) * (s ^ 2 - r ^ 2) / r ^ 2 := by
    rw [he, convert_ratio hr hs, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
  rw [h]
  field_simp
  ring

private theorem affine (D v W z : ℝ) :
    alpha D v W + beta D v W * z =
      2 * D * ((z - 1) * (1 / (1 + W)) + (1 - v ^ 3) * steep v W * (z - v ^ 3)) := by
  unfold alpha beta
  ring

/-- Global nonnegativity. The two positive distances here are arbitrary. -/
theorem nonnegative (hD : 0 < D) (hv : 0 < v) (v1 : v < 1) (hW : 1 < W)
    (hr : 0 < r) (hs : 0 < s) : 0 ≤ value D v W r s := by
  have gp := gamma_pos hv hW
  have sp := steep_pos hv hW
  have hu := div_pos hr hs
  have wp : 0 < W := by linarith
  unfold value
  rw [add_assoc, affine]
  rcases le_total ((r / s) ^ 3) 1 with hl | hl
  · let w := √(1 + T (r / s) / gamma v W)
    have tp := T_pos hu
    have hw : 0 < w := by unfold w; positivity
    have he : gamma v W * (w ^ 2 - 1) = T (r / s) := by
      rw [show w ^ 2 = 1 + T (r / s) / gamma v W from Real.sq_sqrt (by positivity)]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ gp.ne']
    have hb := mul_le_mul_of_nonneg_left (tangent hu hv hW hw he)
      (show 0 ≤ 2 * D * (1 - (r / s) ^ 3) by positivity)
    rw [square hr hs hw D he]
    have sq₁ : 0 ≤ gamma v W * (w * (s ^ 2 - r ^ 2) - D) ^ 2 / r ^ 2 := by positivity
    have sq₂ : 0 ≤ 2 * D * steep v W * ((r / s) ^ 3 - v ^ 3) ^ 2 := by positivity
    simp only [div_eq_mul_inv] at hb sq₁ sq₂ ⊢
    linarith only [hb, sq₁, sq₂]
  have hz := pow_lt_one₀ hv.le v1 (by decide : 3 ≠ 0)
  have h₁ : 0 ≤ ((r / s) ^ 3 - 1) * (1 / (1 + W)) := by positivity
  have h₂ : 0 ≤ (1 - v ^ 3) * steep v W * ((r / s) ^ 3 - v ^ 3) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.le) sp.le) (sub_nonneg.mpr (hz.le.trans hl))
  have base : 0 ≤ (s ^ 2 - r ^ 2) * (1 - (r / s) ^ 3) := by
    apply nonneg_of_mul_nonneg_right _ (T_pos hu)
    rw [← mul_assoc, convert_ratio hr hs]
    nlinarith [mul_nonneg (sq_nonneg (1 - (r / s) ^ 3)) (sq_nonneg r)]
  exact add_nonneg (add_nonneg base (by positivity))
    (mul_nonneg (by positivity) (add_nonneg h₁ h₂))

/-- Exact contact at the prescribed distances. -/
theorem zero (hr : 0 < r) (hrs : r < s) (gap : s ^ 2 - r ^ 2 < D) :
    value D (r / s) (D / (s ^ 2 - r ^ 2)) r s = 0 := by
  have hs := hr.trans hrs
  have h := sub_pos.mpr (pow_lt_pow_left₀ hrs hr.le (by decide : 2 ≠ 0))
  have hW := (one_lt_div h).mpr gap
  unfold value
  rw [add_assoc, affine, square hr hs (zero_lt_one.trans hW) D
    (contact (r / s) hW), div_mul_cancel₀ _ h.ne']
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Ratio
