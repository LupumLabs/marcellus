import Max.Remeshing.SimplexBernsteinDiamondWideData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond comparison quotients of degree `17`

For the quotients by `t - s` of the entries `1` of the forward and reverse differences of
`Max.SimplexBernsteinDiamondWideData` with `k = hp`, of degree `17`, a kernel check that the data
fit the stated degree and that the least entry of `bernsteinAffine` on each of the four charts
`T1 = (4, (-2, 2, 0), (-2, 2, 2))`, `T2 = (4, (0, 2, 0), (0, 2, 2))`,
`T3 = (4, (-2, 2, 0), (0, 2, 2))` and `T4 = (4, (0, -2, 0), (2, -2, -2))`, the midpoint subdivision
of the triangle `-1/2 ≤ s ≤ t ≤ 1/2`, is the declared bound. With both checks,
`le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forwardHp1Quotient_fits : Fits 17 forwardHp1Quotient := by decide +kernel

theorem forwardHp1Quotient_least_T1 :
    leastEntry (bernsteinAffine 17 4 (-2, 2, 0) (-2, 2, 2) forwardHp1Quotient) =
      some forwardHp1QuotientBoundT1 := by
  decide +kernel

theorem forwardHp1Quotient_least_T2 :
    leastEntry (bernsteinAffine 17 4 (0, 2, 0) (0, 2, 2) forwardHp1Quotient) =
      some forwardHp1QuotientBoundT2 := by
  decide +kernel

theorem forwardHp1Quotient_least_T3 :
    leastEntry (bernsteinAffine 17 4 (-2, 2, 0) (0, 2, 2) forwardHp1Quotient) =
      some forwardHp1QuotientBoundT3 := by
  decide +kernel

theorem forwardHp1Quotient_least_T4 :
    leastEntry (bernsteinAffine 17 4 (0, -2, 0) (2, -2, -2) forwardHp1Quotient) =
      some forwardHp1QuotientBoundT4 := by
  decide +kernel

theorem reverseHp1Quotient_fits : Fits 17 reverseHp1Quotient := by decide +kernel

theorem reverseHp1Quotient_least_T1 :
    leastEntry (bernsteinAffine 17 4 (-2, 2, 0) (-2, 2, 2) reverseHp1Quotient) =
      some reverseHp1QuotientBoundT1 := by
  decide +kernel

theorem reverseHp1Quotient_least_T2 :
    leastEntry (bernsteinAffine 17 4 (0, 2, 0) (0, 2, 2) reverseHp1Quotient) =
      some reverseHp1QuotientBoundT2 := by
  decide +kernel

theorem reverseHp1Quotient_least_T3 :
    leastEntry (bernsteinAffine 17 4 (-2, 2, 0) (0, 2, 2) reverseHp1Quotient) =
      some reverseHp1QuotientBoundT3 := by
  decide +kernel

theorem reverseHp1Quotient_least_T4 :
    leastEntry (bernsteinAffine 17 4 (0, -2, 0) (2, -2, -2) reverseHp1Quotient) =
      some reverseHp1QuotientBoundT4 := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
