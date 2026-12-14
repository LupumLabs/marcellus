import Navier.Analysis.ShearColumnSupport

/-! # Pricing the fifth-order sideband estimate for a pure roll -/

namespace Navier.Shear.Nonlinear.Column

set_option autoImplicit false

/-- The residual after linearizing at unit coupling has a positive
quadratic factor throughout the three-unit roll range. -/
theorem roll_price {b k : ℝ} (hb : 0 ≤ b) (hB : b ≤ 3)
    (hl : 0.5229*b ≤ k) (hh : k ≤ 0.523*b) :
    6*k*(0.4771 - 0.1403*k^2 + 0.0266*k^4) + 0.0975 + 0.023*b^2 ≤
      1.665 + 0.192*b^2 := by
  have pos : 0 ≤ k := by linarith
  have top : k ≤ 1.57 := by linarith
  have factor : 0.8 ≤ 1.6622 + 0.363*k - 0.3192*k^2 - 0.1596*k^3 := by
    linarith only [top, pow_le_pow_left₀ pos top 2, pow_le_pow_left₀ pos top 3,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos top 2) pos,
      mul_le_mul_of_nonneg_left top pos]
  have clock : 0.617*k^2 ≤ 0.169*b^2 := by
    linarith only [pow_le_pow_left₀ pos hh 2, sq_nonneg b]
  linarith only [clock, mul_le_mul_of_nonneg_right factor (sq_nonneg (k-1)),
    sq_nonneg (k-1 + 0.06175)]

end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.roll_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.roll_price
