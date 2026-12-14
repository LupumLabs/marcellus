import Max.Remeshing.SimplexBernsteinDiamondData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond order polynomials

For the cross entries `(0, 0)` and the quotients of the entries `(0, 1)` and `(1, 0)` of
`U_sᵀ G(s, t) U_t`, the frame forms `u_aᵀ G_a u_a` and `v_aᵀ G_a v_a`, and the start forms
`U_aᵀ G_a k_a` of `Max.SimplexBernsteinDiamondData`, a kernel check that the data fit the stated
degree and that the least entry of `bernsteinAffine` after `s = -1/4 + x/2`,
`t = -1/4 + (x + z)/2` is the declared bound. Polynomials of one variable are read in the first
variable through `liftS`.
With both checks, `le_eval_signed_of_bernstein` makes the bound a lower bound on
`-1/4 ≤ s ≤ t ≤ 1/4`.
-/

namespace Max.SimplexBernsteinDiamondData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross00_fits : Fits 10 cross00 := by decide +kernel

theorem cross00_least :
    leastEntry (bernsteinAffine 10 4 (-1, 2, 0) (-1, 2, 2) cross00) =
      some cross00Bound := by
  decide +kernel

theorem cross01Quotient_fits : Fits 13 cross01Quotient := by decide +kernel

theorem cross01Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) cross01Quotient) =
      some cross01QuotientBound := by
  decide +kernel

theorem cross10Quotient_fits : Fits 13 cross10Quotient := by decide +kernel

theorem cross10Quotient_least :
    leastEntry (bernsteinAffine 13 4 (-1, 2, 0) (-1, 2, 2) cross10Quotient) =
      some cross10QuotientBound := by
  decide +kernel

theorem frameUGram_fits : Fits 10 (liftS frameUGram) := by decide +kernel

theorem frameUGram_least :
    leastEntry (bernsteinAffine 10 4 (-1, 2, 0) (-1, 2, 2) (liftS frameUGram)) =
      some frameUGramBound := by
  decide +kernel

theorem frameVGram_fits : Fits 20 (liftS frameVGram) := by decide +kernel

theorem frameVGram_least :
    leastEntry (bernsteinAffine 20 4 (-1, 2, 0) (-1, 2, 2) (liftS frameVGram)) =
      some frameVGramBound := by
  decide +kernel

theorem start0_fits : Fits 10 (liftS start0) := by decide +kernel

theorem start0_least :
    leastEntry (bernsteinAffine 10 4 (-1, 2, 0) (-1, 2, 2) (liftS start0)) =
      some start0Bound := by
  decide +kernel

theorem start1_fits : Fits 14 (liftS start1) := by decide +kernel

theorem start1_least :
    leastEntry (bernsteinAffine 14 4 (-1, 2, 0) (-1, 2, 2) (liftS start1)) =
      some start1Bound := by
  decide +kernel

theorem startMinus0_fits : Fits 10 (liftS startMinus0) := by decide +kernel

theorem startMinus0_least :
    leastEntry (bernsteinAffine 10 4 (-1, 2, 0) (-1, 2, 2) (liftS startMinus0)) =
      some startMinus0Bound := by
  decide +kernel

theorem startMinus1_fits : Fits 14 (liftS startMinus1) := by decide +kernel

theorem startMinus1_least :
    leastEntry (bernsteinAffine 14 4 (-1, 2, 0) (-1, 2, 2) (liftS startMinus1)) =
      some startMinus1Bound := by
  decide +kernel

end Max.SimplexBernsteinDiamondData
