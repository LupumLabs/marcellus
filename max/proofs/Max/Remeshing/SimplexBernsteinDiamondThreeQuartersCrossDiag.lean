import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the last cross entry

For the cross entry `(1, 1)` of `U_sᵀ F(s, t) U_t` of
`Max.SimplexBernsteinDiamondThreeQuartersData`, of degree `22`, a kernel check that the data fit
that degree and that the least entry of `bernsteinAffine` on the main chart `(4, (-3, 6, 0), (-3, 6,
6))`, the triangle `-3/4 ≤ s ≤ t ≤ 3/4`, is the declared bound. With the degree check,
`le_eval_affine_of_bernstein` makes each bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross11_fits : Fits 22 cross11 := by decide +kernel

theorem cross11_least :
    leastEntry (bernsteinAffine 22 4 (-3, 6, 0) (-3, 6, 6) cross11) =
      some cross11Bound := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
