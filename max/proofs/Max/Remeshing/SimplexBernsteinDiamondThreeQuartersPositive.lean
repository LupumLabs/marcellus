import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the frame form, the scale and the first cross entry

For the form `u_aᵀ K_a u_a`, the scale `c_a` and the cross entry `(0, 0)` of `U_sᵀ F(s, t) U_t` of
`Max.SimplexBernsteinDiamondThreeQuartersData`, a kernel check that the data fit the stated degree
and that the least entry of `bernsteinAffine` on the main chart `(4, (-3, 6, 0), (-3, 6, 6))`, the
triangle `-3/4 ≤ s ≤ t ≤ 3/4`, is the declared bound. Polynomials of one variable are read in the
first variable through `liftS`. With the degree check, `le_eval_affine_of_bernstein` makes each
bound a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

theorem frameUK_fits : Fits 16 (liftS frameUK) := by decide +kernel

theorem frameUK_least :
    leastEntry (bernsteinAffine 16 4 (-3, 6, 0) (-3, 6, 6) (liftS frameUK)) =
      some frameUKBound := by
  decide +kernel

theorem scale_fits : Fits 6 (liftS scale) := by decide +kernel

theorem scale_least :
    leastEntry (bernsteinAffine 6 4 (-3, 6, 0) (-3, 6, 6) (liftS scale)) =
      some scaleBound := by
  decide +kernel

theorem cross00_fits : Fits 16 cross00 := by decide +kernel

theorem cross00_least :
    leastEntry (bernsteinAffine 16 4 (-3, 6, 0) (-3, 6, 6) cross00) =
      some cross00Bound := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
