import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the rectangle determinant remainder

The variables h and z are the squared, bounded contact and test parameters.
Clearing the double contacts leaves a bivariate polynomial with mixed signs
in the monomial basis. The Bernstein basis on the unit square gives a direct
positive certificate. Its binomial factors are included in the coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectPoly

set_option autoImplicit false
noncomputable section

/-- The residual polynomial, of bidegree (8,4). -/
def residual (h z : ℝ) : ℝ :=
  675 + 4050 * h + 6570 * h ^ 2 + 2680 * h ^ 3 + 347 * h ^ 4 + 14 * h ^ 5 +
  z * (540 + 4167 * h + 13596 * h ^ 2 + 11355 * h ^ 3 - 932 * h ^ 4 -
    67 * h ^ 5 + 12 * h ^ 6 + h ^ 7) +
  z ^ 2 * (108 + 468 * h - 1197 * h ^ 2 - 4074 * h ^ 3 - 2377 * h ^ 4 -
    1328 * h ^ 5 + 217 * h ^ 6 - 10 * h ^ 7 + h ^ 8) +
  z ^ 3 * (-891 * h - 5652 * h ^ 2 - 12195 * h ^ 3 - 8784 * h ^ 4 -
    1217 * h ^ 5 + 68 * h ^ 6 - h ^ 7) +
  z ^ 4 * (-216 * h - 1287 * h ^ 2 - 2724 * h ^ 3 - 1914 * h ^ 4 - 12 * h ^ 5 + 9 * h ^ 6)

private def row (z a b c d e : ℝ) : ℝ :=
  a * (1 - z) ^ 4 + b * z * (1 - z) ^ 3 + c * z ^ 2 * (1 - z) ^ 2 +
  d * z ^ 3 * (1 - z) + e * z ^ 4

/-- The same polynomial with 44 positive coefficients and one zero. -/
def bernstein (h z : ℝ) : ℝ :=
  (1 - h) ^ 8 * row z 675 3240 5778 4536 1323 +
  h * (1 - h) ^ 7 * row z 9450 46287 83493 65034 18162 +
  h ^ 2 * (1 - h) ^ 6 * row z 53820 273165 501678 387252 102120 +
  h ^ 3 * (1 - h) ^ 5 * row z 164950 870478 1626354 1236256 300448 +
  h ^ 4 * (1 - h) ^ 4 * row z 301297 1648616 3121304 2316224 499840 +
  h ^ 5 * (1 - h) ^ 3 * row z 339152 1914368 3655104 2621184 473088 +
  h ^ 6 * (1 - h) ^ 2 * row z 231424 1340032 2567680 1759232 237568 +
  h ^ 7 * (1 - h) * row z 88000 519936 995328 643072 49152 +
  h ^ 8 * row z 14336 86016 163840 98304 0

set_option maxHeartbeats 2500000 in
theorem bernstein_eq (h z : ℝ) : bernstein h z = residual h z := by
  unfold bernstein row residual
  ring

/-- Strict positivity includes the anchor parameter z = 0. -/
theorem residual_pos {h z : ℝ} (hh : 0 ≤ h) (hu : h < 1) (hz : 0 ≤ z) (hv : z < 1) :
    0 < residual h z := by
  have h₁ := sub_pos.mpr hu
  have z₁ := sub_pos.mpr hv
  rw [← bernstein_eq]
  unfold bernstein row
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectPoly
