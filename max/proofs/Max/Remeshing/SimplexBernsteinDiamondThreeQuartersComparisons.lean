import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersIdentities

/-!
# Comparison identities for the diamond order polynomials of the interval `[-3/4, 3/4]`

Kernel checks that the literal forward differences of
`Max.SimplexBernsteinDiamondThreeQuartersData` are `U_tᵀ (3 d_s c_t f_t - c_s G(s, t)ᵀ q_s)` and the
literal reverse differences are `U_sᵀ (3 d_t c_s f_s - c_t G(s, t) q_t)`, computed from the cross
Gram `G(s, t)` (`gramAt`), the load `f_a` (`loadAt`), `d_a` (`loadScale`) and
`4 q_a = loadTarget` of `Max.SimplexBernsteinDiamondIdentities`, the frame `U_a` and the scale
`c_a`, and that each forward difference is `(t - s) (1 - t)` and each reverse difference
`(t - s) (1 + s)` times its literal quotient. Lean checks these identities, not the integrals
behind the moment data.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein
open Max.SimplexBernsteinDiamondData (gramAt gap loadScale loadAt loadTarget)

set_option autoImplicit false

/-- Through `frameAt`, `gramAt`, `loadAt`, `loadScale`, `loadTarget` and `scale`, for `i < 2` entry
`i` of `U_tᵀ (3 d_s c_t f_t - c_s G(s, t)ᵀ q_s)` with `q = loadTarget / 4`. -/
def forwardExpr (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].map fun k => mul (liftT (frameAt k i))
    (sub (smul 3 (mul (liftS loadScale) (mul (liftT scale) (liftT (loadAt k)))))
      (mul (liftS scale) (smul (1 / 4)
        (sumTables ([0, 1].map fun l => mul (gramAt l k) (liftS (loadTarget l))))))))

/-- Through `frameAt`, `gramAt`, `loadAt`, `loadScale`, `loadTarget` and `scale`, for `i < 2` entry
`i` of `U_sᵀ (3 d_t c_s f_s - c_t G(s, t) q_t)` with `q = loadTarget / 4`. -/
def reverseExpr (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].map fun k => mul (liftS (frameAt k i))
    (sub (smul 3 (mul (liftT loadScale) (mul (liftS scale) (liftS (loadAt k)))))
      (mul (liftT scale) (smul (1 / 4)
        (sumTables ([0, 1].map fun l => mul (gramAt k l) (liftT (loadTarget l))))))))

theorem forward0_identity : zeroTable (sub forward0 (forwardExpr 0)) = true := by decide +kernel
theorem forward1_identity : zeroTable (sub forward1 (forwardExpr 1)) = true := by decide +kernel
theorem reverse0_identity : zeroTable (sub reverse0 (reverseExpr 0)) = true := by decide +kernel
theorem reverse1_identity : zeroTable (sub reverse1 (reverseExpr 1)) = true := by decide +kernel

theorem forward0_quotient :
    zeroTable (sub (mulAffine gap (mulAffine upperGap forward0Quotient)) forward0) = true := by
  decide +kernel
theorem forward1_quotient :
    zeroTable (sub (mulAffine gap (mulAffine upperGap forward1Quotient)) forward1) = true := by
  decide +kernel
theorem reverse0_quotient :
    zeroTable (sub (mulAffine gap (mulAffine lowerGap reverse0Quotient)) reverse0) = true := by
  decide +kernel
theorem reverse1_quotient :
    zeroTable (sub (mulAffine gap (mulAffine lowerGap reverse1Quotient)) reverse1) = true := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
