import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the reverse comparison quotient of degree `22` on `F2`

For the quotient of the entry `1` of the reverse difference of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `22`, a kernel check that the least entry
of `bernsteinAffine` on the chart `F2 = (8, (-3, 3, -3), (-3, 3, 9))` is the declared bound.
`reverse1Quotient_fits` of `Max.SimplexBernsteinDiamondThreeQuartersReverseH2` checks the degree.
With the degree check, `le_eval_affine_of_bernstein` makes each bound a lower bound on the image of
its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem reverse1Quotient_least_F2 :
    leastEntry (bernsteinAffine 22 8 (-3, 3, -3) (-3, 3, 9) reverse1Quotient) =
      some reverse1QuotientBoundF2 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
