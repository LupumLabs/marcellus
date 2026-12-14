import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the forward comparison quotient of degree `22` on `H1`

For the quotient of the entry `1` of the forward difference of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `22`, a kernel check that the data fit
that degree and that the least entry of `bernsteinAffine` on the chart
`H1 = (4, (-3, 3, 0), (-3, 3, 6))` is the declared bound. With the degree check,
`le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forward1Quotient_fits : Fits 22 forward1Quotient := by decide +kernel

theorem forward1Quotient_least_H1 :
    leastEntry (bernsteinAffine 22 4 (-3, 3, 0) (-3, 3, 6) forward1Quotient) =
      some forward1QuotientBoundH1 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
