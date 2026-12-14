import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the comparison quotients of degree `18`

For the quotients of the entries `0` of the forward and reverse differences of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `18`, a kernel check that the data fit
that degree and that the least entry of `bernsteinAffine` on each stated chart is the declared
bound. The forward quotient is checked on `F1 = (8, (-6, 3, 0), (-6, 3, 12))`, `F2 = (8, (-3, 3,
-3), (-3, 3, 9))` and `H2 = (4, (0, 3, -3), (0, 3, 3))`, the reverse quotient on `H1 = (4, (-3, 3,
0), (-3, 3, 6))`, `F3 = (8, (0, 3, -6), (0, 3, 6))` and `F4 = (8, (3, 3, -9), (3, 3, 3))`. With the
degree check, `le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its
chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forward0Quotient_fits : Fits 18 forward0Quotient := by decide +kernel

theorem forward0Quotient_least_F1 :
    leastEntry (bernsteinAffine 18 8 (-6, 3, 0) (-6, 3, 12) forward0Quotient) =
      some forward0QuotientBoundF1 := by
  decide +kernel

theorem forward0Quotient_least_F2 :
    leastEntry (bernsteinAffine 18 8 (-3, 3, -3) (-3, 3, 9) forward0Quotient) =
      some forward0QuotientBoundF2 := by
  decide +kernel

theorem forward0Quotient_least_H2 :
    leastEntry (bernsteinAffine 18 4 (0, 3, -3) (0, 3, 3) forward0Quotient) =
      some forward0QuotientBoundH2 := by
  decide +kernel

theorem reverse0Quotient_fits : Fits 18 reverse0Quotient := by decide +kernel

theorem reverse0Quotient_least_H1 :
    leastEntry (bernsteinAffine 18 4 (-3, 3, 0) (-3, 3, 6) reverse0Quotient) =
      some reverse0QuotientBoundH1 := by
  decide +kernel

theorem reverse0Quotient_least_F3 :
    leastEntry (bernsteinAffine 18 8 (0, 3, -6) (0, 3, 6) reverse0Quotient) =
      some reverse0QuotientBoundF3 := by
  decide +kernel

theorem reverse0Quotient_least_F4 :
    leastEntry (bernsteinAffine 18 8 (3, 3, -9) (3, 3, 3) reverse0Quotient) =
      some reverse0QuotientBoundF4 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
