import Navier.Stokes3FrameInitCapture.ProductRangeBox

/-! Boundary fixtures for the captured Q48 product followed by outward rounding. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3FrameInitCapture.ProductRange

namespace Navier.Stokes3FrameInitCapture.ProductRangeRegressions

set_option autoImplicit false

private abbrev minimum := Aeneas.Std.core.num.I128.MIN
private abbrev maximum := Aeneas.Std.core.num.I128.MAX

private def interval (lower upper : I128) : FrameValuesArithmetic.Words :=
  Array.make 2#usize [lower, upper]

private def unitInterval := interval 1#i128 1#i128

/-- The floor accepts the signed minimum, so excluding it from every corner is too strict. -/
theorem minimum_at_lower_endpoint :
    check minimum.val 0 1 1 = true ∧
    run (interval minimum 0#i128) unitInterval =
      ok (interval (-604462909807314587353088)#i128 0#i128) := by
  constructor <;> with_unfolding_all rfl

/-- The four products fit, but the ceiling first negates the upper endpoint. -/
theorem minimum_at_upper_endpoint :
    check minimum.val minimum.val 1 1 = false ∧
    row.kernel.product (interval minimum minimum) unitInterval = ok (interval minimum minimum) ∧
    row.kernel.ceil_shift minimum = .fail .integerOverflow ∧
    run (interval minimum minimum) unitInterval = .fail .integerOverflow := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Only the second corner fails. Its mathematical Q48 floor would still fit. -/
theorem second_corner_overflows_before_rounding :
    check (-2) (-1) 1 maximum.val = false ∧
    (-2)#i128 * 1#i128 = ok (-2)#i128 ∧
    (-2)#i128 * maximum = Result.fail .integerOverflow ∧
    (-1)#i128 * 1#i128 = ok (-1)#i128 ∧
    (-1)#i128 * maximum = ok (-170141183460469231731687303715884105727)#i128 ∧
    ((-2 : Int) * maximum.val) / scale = -(2 ^ 80) ∧
    -((1 : Int) / scale) = 0 ∧
    run (interval (-2)#i128 (-1)#i128) (interval 1#i128 maximum) = .fail .integerOverflow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- Dividing a negative nonintegral product truncates toward zero, but its lower word must floor. -/
theorem negative_fraction_rounds_outward :
    run (interval (-1)#i128 (-1)#i128) unitInterval = ok (interval (-1)#i128 0#i128) := by
  with_unfolding_all rfl

/-- Exact negative quotients must leave both endpoints equal. -/
theorem exact_negative_quotient :
    run (interval (-281474976710656)#i128 (-281474976710656)#i128) unitInterval =
      ok (interval (-1)#i128 (-1)#i128) := by
  with_unfolding_all rfl

/-- The largest signed product is admitted, and its Q48 ceiling increases the quotient. -/
theorem maximum_at_upper_endpoint :
    check 0 maximum.val 1 1 = true ∧
    run (interval 0#i128 maximum) unitInterval =
      ok (interval 0#i128 604462909807314587353088#i128) := by
  constructor <;> with_unfolding_all rfl

/-- Ordered boxes can touch the signed maximum when every corner has enough room to round. -/
theorem box_checker_accepts_maximum :
    ProductRangeBox.check (interval 0#i128 maximum) unitInterval = true := by
  with_unfolding_all rfl

/-- A box containing a minimum corner also contains a singleton that cannot round. -/
theorem box_checker_rejects_minimum_corner :
    ProductRangeBox.check (interval minimum 0#i128) unitInterval = false := by
  with_unfolding_all rfl

/-- The bounds alone would admit this fixture, so rejection tests the order check. -/
theorem box_checker_rejects_reversed_interval :
    ProductRangeBox.check (interval 1#i128 0#i128) unitInterval = false := by
  with_unfolding_all rfl

end Navier.Stokes3FrameInitCapture.ProductRangeRegressions
