import Max.Remeshing.SimplexBernsteinDiamondData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein table of the diamond cross entry `(1, 1)`

For the entry `(1, 1)` of `U_sᵀ G(s, t) U_t`, of degree `20`, a kernel check that the data fit the
stated degree and that the least entry of `bernsteinAffine` after `s = -1/4 + x/2`,
`t = -1/4 + (x + z)/2` is the declared bound.
With both checks, `le_eval_signed_of_bernstein` makes the bound a lower bound on
`-1/4 ≤ s ≤ t ≤ 1/4`.
-/

namespace Max.SimplexBernsteinDiamondData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross11_fits : Fits 20 cross11 := by decide +kernel

theorem cross11_least :
    leastEntry (bernsteinAffine 20 4 (-1, 2, 0) (-1, 2, 2) cross11) =
      some cross11Bound := by
  decide +kernel

end Max.SimplexBernsteinDiamondData
