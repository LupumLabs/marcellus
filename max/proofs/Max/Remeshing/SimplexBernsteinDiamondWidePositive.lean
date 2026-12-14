import Max.Remeshing.SimplexBernsteinDiamondWideData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Bernstein tables of the diamond order polynomials of the wider interval

For the cross entry `(0, 0)` and the quotients by `t - s` of the entries `(0, 1)` and `(1, 0)` of
`U_sᵀ G(s, t) U_t`, the frame form `u_aᵀ G_a u_a`, the start forms `U_aᵀ G_a k_a` for `k = h` and
`k = hp`, and the brackets `det[h_a, q_a]` and `det[q_a, hp_a]` of
`Max.SimplexBernsteinDiamondWideData`, a kernel check that the data fit the stated degree and that
the least entry of `bernsteinAffine` on the stated chart is the declared bound. Polynomials of one
variable are read in the first variable through `liftS`. Every polynomial here except
`det[q_a, hp_a]` is checked on the main chart `(2, (-1, 2, 0), (-1, 2, 2))`, the triangle
`-1/2 ≤ s ≤ t ≤ 1/2`; `det[q_a, hp_a]` is checked on the charts `T1 = (4, (-2, 2, 0), (-2, 2, 2))`
and `T2 = (4, (0, 2, 0), (0, 2, 2))`, whose images contain the diagonal points `(a, a)` with
`-1/2 ≤ a ≤ 0` and `0 ≤ a ≤ 1/2`. With both checks, `le_eval_affine_of_bernstein` makes each bound
a lower bound on the image of its chart.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein

set_option autoImplicit false

theorem cross00_fits : Fits 10 cross00 := by decide +kernel

theorem cross00_least :
    leastEntry (bernsteinAffine 10 2 (-1, 2, 0) (-1, 2, 2) cross00) =
      some cross00Bound := by
  decide +kernel

theorem cross01Quotient_fits : Fits 13 cross01Quotient := by decide +kernel

theorem cross01Quotient_least :
    leastEntry (bernsteinAffine 13 2 (-1, 2, 0) (-1, 2, 2) cross01Quotient) =
      some cross01QuotientBound := by
  decide +kernel

theorem cross10Quotient_fits : Fits 13 cross10Quotient := by decide +kernel

theorem cross10Quotient_least :
    leastEntry (bernsteinAffine 13 2 (-1, 2, 0) (-1, 2, 2) cross10Quotient) =
      some cross10QuotientBound := by
  decide +kernel

theorem frameUGram_fits : Fits 10 (liftS frameUGram) := by decide +kernel

theorem frameUGram_least :
    leastEntry (bernsteinAffine 10 2 (-1, 2, 0) (-1, 2, 2) (liftS frameUGram)) =
      some frameUGramBound := by
  decide +kernel

theorem startH0_fits : Fits 10 (liftS startH0) := by decide +kernel

theorem startH0_least :
    leastEntry (bernsteinAffine 10 2 (-1, 2, 0) (-1, 2, 2) (liftS startH0)) =
      some startH0Bound := by
  decide +kernel

theorem startH1_fits : Fits 14 (liftS startH1) := by decide +kernel

theorem startH1_least :
    leastEntry (bernsteinAffine 14 2 (-1, 2, 0) (-1, 2, 2) (liftS startH1)) =
      some startH1Bound := by
  decide +kernel

theorem startHp0_fits : Fits 14 (liftS startHp0) := by decide +kernel

theorem startHp0_least :
    leastEntry (bernsteinAffine 14 2 (-1, 2, 0) (-1, 2, 2) (liftS startHp0)) =
      some startHp0Bound := by
  decide +kernel

theorem startHp1_fits : Fits 18 (liftS startHp1) := by decide +kernel

theorem startHp1_least :
    leastEntry (bernsteinAffine 18 2 (-1, 2, 0) (-1, 2, 2) (liftS startHp1)) =
      some startHp1Bound := by
  decide +kernel

theorem bracketH_fits : Fits 6 (liftS bracketH) := by decide +kernel

theorem bracketH_least :
    leastEntry (bernsteinAffine 6 2 (-1, 2, 0) (-1, 2, 2) (liftS bracketH)) =
      some bracketHBound := by
  decide +kernel

theorem bracketHp_fits : Fits 10 (liftS bracketHp) := by decide +kernel

theorem bracketHp_least_T1 :
    leastEntry (bernsteinAffine 10 4 (-2, 2, 0) (-2, 2, 2) (liftS bracketHp)) =
      some bracketHpBoundT1 := by
  decide +kernel

theorem bracketHp_least_T2 :
    leastEntry (bernsteinAffine 10 4 (0, 2, 0) (0, 2, 2) (liftS bracketHp)) =
      some bracketHpBoundT2 := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
