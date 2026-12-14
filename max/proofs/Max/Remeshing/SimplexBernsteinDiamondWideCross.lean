import Max.Remeshing.SimplexBernsteinDiamondWideData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond forms of degree `20` on the wider interval

For the entry `(1, 1)` of `U_sᵀ G(s, t) U_t` and the frame form `v_aᵀ G_a v_a` of
`Max.SimplexBernsteinDiamondWideData`, both of degree `20`, a kernel check that the data fit the
stated degree and that the least entry of `bernsteinAffine` on the main chart
`(2, (-1, 2, 0), (-1, 2, 2))`, the triangle `-1/2 ≤ s ≤ t ≤ 1/2`, is the declared bound; the form of
one variable is read in the first variable through `liftS`. With both checks,
`le_eval_affine_of_bernstein` makes each bound a lower bound on that triangle.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross11_fits : Fits 20 cross11 := by decide +kernel

theorem cross11_least :
    leastEntry (bernsteinAffine 20 2 (-1, 2, 0) (-1, 2, 2) cross11) =
      some cross11Bound := by
  decide +kernel

theorem frameVGram_fits : Fits 20 (liftS frameVGram) := by decide +kernel

theorem frameVGram_least :
    leastEntry (bernsteinAffine 20 2 (-1, 2, 0) (-1, 2, 2) (liftS frameVGram)) =
      some frameVGramBound := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
