import Max.Hypotheses.Electrostatics.KernelJetsOctic
import Max.Hypotheses.Electrostatics.KernelJetsThreshold

/-! # Scalar bounds for a quartic, sextic and octic separator

The partial sum through degree six is affine in the horizontal quartic r.
In the full sum, completing the square in r gives a uniform bound on the
strip. A separate sum of squares works on the meridians at every height.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Triple

set_option autoImplicit false
noncomputable section

open Cubic JetControl

def partialSum (t r : ℝ) := symFour 1000 0 t r + symSix 303 277 t r

def total (t r : ℝ) :=
  partialSum t r + (61 * P₈ t + 114 * ((65*t^2 - 26*t + 1)*r) + 58 * (2*r^2 - (1-t)^4))

theorem prefix_bound {t r : ℝ} (ht : 0 ≤ t) (hs : t ≤ 29/250)
    (lo : -(1-t)^2 ≤ r) (hi : r ≤ (1-t)^2) : 1 ≤ partialSum t r := by
  unfold partialSum symFour symSix
  have h := sub_nonneg.mpr hs
  rcases le_total (11*t-1) 0 with sign | sign
  · linarith only [mul_le_mul_of_nonpos_left hi sign, mul_nonneg ht h, ht, pow_nonneg ht 3]
  · linarith only [mul_le_mul_of_nonneg_left lo sign, h, sq_nonneg (29/250-t),
      mul_nonneg ht (sq_nonneg (29/250-t))]

theorem strip_bound {t r : ℝ} (ht : 0 ≤ t) (hs : t ≤ 29/250) : 1 ≤ total t r := by
  unfold total partialSum symFour symSix P₈
  have h := sub_nonneg.mpr hs
  linarith only [sq_nonneg (232*r + 7410*t^2 + 83*t - 163), h, sq_nonneg (29/250-t),
    mul_nonneg (sq_nonneg t) h, mul_nonneg (pow_nonneg ht 3) h]

theorem meridian_bound (t : ℝ) : 1 ≤ total t ((1-t)^2) := by
  unfold total partialSum symFour symSix P₈
  linarith only [sq_nonneg (1348439 * (t^2 + 2/15) - 1044410*t),
    sq_nonneg (8*t-3), sq_nonneg t]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Triple
