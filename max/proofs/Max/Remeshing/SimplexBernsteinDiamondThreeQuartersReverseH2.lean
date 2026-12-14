import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the reverse comparison quotient of degree `22` on `H2`

For the quotient of the entry `1` of the reverse difference of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `22`, a kernel check that the data fit
that degree and that the least entry of `bernsteinAffine` on the chart
`H2 = (4, (0, 3, -3), (0, 3, 3))` is the declared bound. With the degree check,
`le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem reverse1Quotient_fits : Fits 22 reverse1Quotient := by decide +kernel

theorem reverse1Quotient_least_H2 :
    leastEntry (bernsteinAffine 22 4 (0, 3, -3) (0, 3, 3) reverse1Quotient) =
      some reverse1QuotientBoundH2 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
