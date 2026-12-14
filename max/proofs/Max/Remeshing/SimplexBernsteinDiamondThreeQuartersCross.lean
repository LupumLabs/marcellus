import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the off-diagonal cross entries

For the quotients by `t - s` of the cross entries `(0, 1)` and `(1, 0)` of `U_sᵀ F(s, t) U_t` of
`Max.SimplexBernsteinDiamondThreeQuartersData`, a kernel check that the data fit degree `17` and
that the least entry of `bernsteinAffine` on each of the halves `H1 = (4, (-3, 3, 0), (-3, 3, 6))`
and `H2 = (4, (0, 3, -3), (0, 3, 3))` of the triangle `-3/4 ≤ s ≤ t ≤ 3/4` is the declared bound.
With the degree check, `le_eval_affine_of_bernstein` makes each bound a lower bound on the image of
its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross01Quotient_fits : Fits 17 cross01Quotient := by decide +kernel

theorem cross01Quotient_least_H1 :
    leastEntry (bernsteinAffine 17 4 (-3, 3, 0) (-3, 3, 6) cross01Quotient) =
      some cross01QuotientBoundH1 := by
  decide +kernel

theorem cross01Quotient_least_H2 :
    leastEntry (bernsteinAffine 17 4 (0, 3, -3) (0, 3, 3) cross01Quotient) =
      some cross01QuotientBoundH2 := by
  decide +kernel

theorem cross10Quotient_fits : Fits 17 cross10Quotient := by decide +kernel

theorem cross10Quotient_least_H1 :
    leastEntry (bernsteinAffine 17 4 (-3, 3, 0) (-3, 3, 6) cross10Quotient) =
      some cross10QuotientBoundH1 := by
  decide +kernel

theorem cross10Quotient_least_H2 :
    leastEntry (bernsteinAffine 17 4 (0, 3, -3) (0, 3, 3) cross10Quotient) =
      some cross10QuotientBoundH2 := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
