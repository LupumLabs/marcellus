import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the forward comparison quotient of degree `22` on `F4`

For the quotient of the entry `1` of the forward difference of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `22`, a kernel check that the least entry
of `bernsteinAffine` on the chart `F4 = (8, (3, 3, -9), (3, 3, 3))` is the declared bound.
`forward1Quotient_fits` of `Max.SimplexBernsteinDiamondThreeQuartersForwardH1` checks the degree.
With the degree check, `le_eval_affine_of_bernstein` makes each bound a lower bound on the image of
its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forward1Quotient_least_F4 :
    leastEntry (bernsteinAffine 22 8 (3, 3, -9) (3, 3, 3) forward1Quotient) =
      some forward1QuotientBoundF4 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
