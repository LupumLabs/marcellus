import Max.Remeshing.SimplexBernsteinDiamondData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond comparison quotients

For the quotients by `t - s` of the forward and reverse differences of
`Max.SimplexBernsteinDiamondData`, for `k = h` and `k = h^-`, a kernel check that the data fit the
stated degree and that the least entry of `bernsteinAffine` after `s = -1/4 + x/2`,
`t = -1/4 + (x + z)/2` is the declared bound.
With both checks, `le_eval_signed_of_bernstein` makes the bound a lower bound on
`-1/4 ≤ s ≤ t ≤ 1/4`.
-/

namespace Max.SimplexBernsteinDiamondData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forward0Quotient_fits : Fits 9 forward0Quotient := by decide +kernel

theorem forward0Quotient_least :
    leastEntry (bernsteinAffine 9 4 (-1, 2, 0) (-1, 2, 2) forward0Quotient) =
      some forward0QuotientBound := by
  decide +kernel

theorem forward1Quotient_fits : Fits 13 forward1Quotient := by decide +kernel

theorem forward1Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) forward1Quotient) =
      some forward1QuotientBound := by
  decide +kernel

theorem reverse0Quotient_fits : Fits 9 reverse0Quotient := by decide +kernel

theorem reverse0Quotient_least :
    leastEntry (bernsteinAffine 9 4 (-1, 2, 0) (-1, 2, 2) reverse0Quotient) =
      some reverse0QuotientBound := by
  decide +kernel

theorem reverse1Quotient_fits : Fits 13 reverse1Quotient := by decide +kernel

theorem reverse1Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) reverse1Quotient) =
      some reverse1QuotientBound := by
  decide +kernel

theorem forwardMinus0Quotient_fits : Fits 9 forwardMinus0Quotient := by decide +kernel

theorem forwardMinus0Quotient_least :
    leastEntry (bernsteinAffine 9 4 (-1, 2, 0) (-1, 2, 2) forwardMinus0Quotient) =
      some forwardMinus0QuotientBound := by
  decide +kernel

theorem forwardMinus1Quotient_fits : Fits 13 forwardMinus1Quotient := by decide +kernel

theorem forwardMinus1Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) forwardMinus1Quotient) =
      some forwardMinus1QuotientBound := by
  decide +kernel

theorem reverseMinus0Quotient_fits : Fits 9 reverseMinus0Quotient := by decide +kernel

theorem reverseMinus0Quotient_least :
    leastEntry (bernsteinAffine 9 4 (-1, 2, 0) (-1, 2, 2) reverseMinus0Quotient) =
      some reverseMinus0QuotientBound := by
  decide +kernel

theorem reverseMinus1Quotient_fits : Fits 13 reverseMinus1Quotient := by decide +kernel

theorem reverseMinus1Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) reverseMinus1Quotient) =
      some reverseMinus1QuotientBound := by
  decide +kernel

end Max.SimplexBernsteinDiamondData
