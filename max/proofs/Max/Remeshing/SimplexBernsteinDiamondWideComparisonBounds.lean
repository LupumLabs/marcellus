import Max.Remeshing.SimplexBernsteinDiamondWideData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond comparison quotients of the wider interval

For the quotients by `t - s` of the forward and reverse differences of
`Max.SimplexBernsteinDiamondWideData` with `k = h`, and of their entries `0` with `k = hp`, a
kernel check that the data fit the stated degree and that the least entry of `bernsteinAffine` on
the stated chart is the declared bound. The quotients for `h` are checked on the main chart
`(2, (-1, 2, 0), (-1, 2, 2))`, the triangle `-1/2 ≤ s ≤ t ≤ 1/2`. The quotients for `hp` are
checked on each of the four charts `T1 = (4, (-2, 2, 0), (-2, 2, 2))`,
`T2 = (4, (0, 2, 0), (0, 2, 2))`, `T3 = (4, (-2, 2, 0), (0, 2, 2))` and
`T4 = (4, (0, -2, 0), (2, -2, -2))` of its midpoint subdivision. With both checks,
`le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forwardH0Quotient_fits : Fits 9 forwardH0Quotient := by decide +kernel

theorem forwardH0Quotient_least :
    leastEntry (bernsteinAffine 9 2 (-1, 2, 0) (-1, 2, 2) forwardH0Quotient) =
      some forwardH0QuotientBound := by
  decide +kernel

theorem forwardH1Quotient_fits : Fits 13 forwardH1Quotient := by decide +kernel

theorem forwardH1Quotient_least :
    leastEntry (bernsteinAffine 13 2 (-1, 2, 0) (-1, 2, 2) forwardH1Quotient) =
      some forwardH1QuotientBound := by
  decide +kernel

theorem reverseH0Quotient_fits : Fits 9 reverseH0Quotient := by decide +kernel

theorem reverseH0Quotient_least :
    leastEntry (bernsteinAffine 9 2 (-1, 2, 0) (-1, 2, 2) reverseH0Quotient) =
      some reverseH0QuotientBound := by
  decide +kernel

theorem reverseH1Quotient_fits : Fits 13 reverseH1Quotient := by decide +kernel

theorem reverseH1Quotient_least :
    leastEntry (bernsteinAffine 13 2 (-1, 2, 0) (-1, 2, 2) reverseH1Quotient) =
      some reverseH1QuotientBound := by
  decide +kernel

theorem forwardHp0Quotient_fits : Fits 13 forwardHp0Quotient := by decide +kernel

theorem forwardHp0Quotient_least_T1 :
    leastEntry (bernsteinAffine 13 4 (-2, 2, 0) (-2, 2, 2) forwardHp0Quotient) =
      some forwardHp0QuotientBoundT1 := by
  decide +kernel

theorem forwardHp0Quotient_least_T2 :
    leastEntry (bernsteinAffine 13 4 (0, 2, 0) (0, 2, 2) forwardHp0Quotient) =
      some forwardHp0QuotientBoundT2 := by
  decide +kernel

theorem forwardHp0Quotient_least_T3 :
    leastEntry (bernsteinAffine 13 4 (-2, 2, 0) (0, 2, 2) forwardHp0Quotient) =
      some forwardHp0QuotientBoundT3 := by
  decide +kernel

theorem forwardHp0Quotient_least_T4 :
    leastEntry (bernsteinAffine 13 4 (0, -2, 0) (2, -2, -2) forwardHp0Quotient) =
      some forwardHp0QuotientBoundT4 := by
  decide +kernel

theorem reverseHp0Quotient_fits : Fits 13 reverseHp0Quotient := by decide +kernel

theorem reverseHp0Quotient_least_T1 :
    leastEntry (bernsteinAffine 13 4 (-2, 2, 0) (-2, 2, 2) reverseHp0Quotient) =
      some reverseHp0QuotientBoundT1 := by
  decide +kernel

theorem reverseHp0Quotient_least_T2 :
    leastEntry (bernsteinAffine 13 4 (0, 2, 0) (0, 2, 2) reverseHp0Quotient) =
      some reverseHp0QuotientBoundT2 := by
  decide +kernel

theorem reverseHp0Quotient_least_T3 :
    leastEntry (bernsteinAffine 13 4 (-2, 2, 0) (0, 2, 2) reverseHp0Quotient) =
      some reverseHp0QuotientBoundT3 := by
  decide +kernel

theorem reverseHp0Quotient_least_T4 :
    leastEntry (bernsteinAffine 13 4 (0, -2, 0) (2, -2, -2) reverseHp0Quotient) =
      some reverseHp0QuotientBoundT4 := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
