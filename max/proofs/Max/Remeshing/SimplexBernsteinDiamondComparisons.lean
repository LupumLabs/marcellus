import Max.Remeshing.SimplexBernsteinDiamondIdentities

/-!
# Comparison identities for the diamond order polynomials

Kernel checks that the literal forward and reverse differences of
`Max.SimplexBernsteinDiamondData` are `U_tᵀ (G_t k_t - G(s, t)ᵀ k_s)` and
`U_sᵀ (G_s k_s - G(s, t) k_t)` for `k = h` and `k = h^-`, computed from the cross Gram, the frame
and the fields, and that each is `t - s` times its literal quotient. Lean checks these
identities, not the integrals behind the moment data.
-/

namespace Max.SimplexBernsteinDiamondData

open Max.SimplexBernstein

set_option autoImplicit false

theorem forward0_identity : zeroTable (sub forward0 (forwardExpr weightAt 0)) = true := by
  decide +kernel
theorem forward1_identity : zeroTable (sub forward1 (forwardExpr weightAt 1)) = true := by
  decide +kernel
theorem reverse0_identity : zeroTable (sub reverse0 (reverseExpr weightAt 0)) = true := by
  decide +kernel
theorem reverse1_identity : zeroTable (sub reverse1 (reverseExpr weightAt 1)) = true := by
  decide +kernel
theorem forwardMinus0_identity :
    zeroTable (sub forwardMinus0 (forwardExpr weightMinusAt 0)) = true := by decide +kernel
theorem forwardMinus1_identity :
    zeroTable (sub forwardMinus1 (forwardExpr weightMinusAt 1)) = true := by decide +kernel
theorem reverseMinus0_identity :
    zeroTable (sub reverseMinus0 (reverseExpr weightMinusAt 0)) = true := by decide +kernel
theorem reverseMinus1_identity :
    zeroTable (sub reverseMinus1 (reverseExpr weightMinusAt 1)) = true := by decide +kernel

theorem forward0_quotient : zeroTable (sub (mulAffine gap forward0Quotient) forward0) = true := by
  decide +kernel
theorem forward1_quotient : zeroTable (sub (mulAffine gap forward1Quotient) forward1) = true := by
  decide +kernel
theorem reverse0_quotient : zeroTable (sub (mulAffine gap reverse0Quotient) reverse0) = true := by
  decide +kernel
theorem reverse1_quotient : zeroTable (sub (mulAffine gap reverse1Quotient) reverse1) = true := by
  decide +kernel
theorem forwardMinus0_quotient :
    zeroTable (sub (mulAffine gap forwardMinus0Quotient) forwardMinus0) = true := by
  decide +kernel
theorem forwardMinus1_quotient :
    zeroTable (sub (mulAffine gap forwardMinus1Quotient) forwardMinus1) = true := by
  decide +kernel
theorem reverseMinus0_quotient :
    zeroTable (sub (mulAffine gap reverseMinus0Quotient) reverseMinus0) = true := by
  decide +kernel
theorem reverseMinus1_quotient :
    zeroTable (sub (mulAffine gap reverseMinus1Quotient) reverseMinus1) = true := by
  decide +kernel

end Max.SimplexBernsteinDiamondData
