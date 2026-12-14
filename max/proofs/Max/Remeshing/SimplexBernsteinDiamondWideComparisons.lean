import Max.Remeshing.SimplexBernsteinDiamondWideIdentities

/-!
# Comparison identities for the diamond order polynomials of the wider interval

Kernel checks that the literal forward and reverse differences of
`Max.SimplexBernsteinDiamondWideData` are `U_tᵀ (G_t k_t - G(s, t)ᵀ k_s)` and
`U_sᵀ (G_s k_s - G(s, t) k_t)` for `k = h` and `k = hp`, computed from the cross Gram of
`Max.SimplexBernsteinDiamondData`, the frame and the fields, and that each is `t - s` times its
literal quotient. Lean checks these identities, not the integrals behind the moment data.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein
open Max.SimplexBernsteinDiamondData (gap)

set_option autoImplicit false

theorem forwardH0_identity : zeroTable (sub forwardH0 (forwardExpr weightHAt 0)) = true := by
  decide +kernel
theorem forwardH1_identity : zeroTable (sub forwardH1 (forwardExpr weightHAt 1)) = true := by
  decide +kernel
theorem reverseH0_identity : zeroTable (sub reverseH0 (reverseExpr weightHAt 0)) = true := by
  decide +kernel
theorem reverseH1_identity : zeroTable (sub reverseH1 (reverseExpr weightHAt 1)) = true := by
  decide +kernel
theorem forwardHp0_identity : zeroTable (sub forwardHp0 (forwardExpr weightHpAt 0)) = true := by
  decide +kernel
theorem forwardHp1_identity : zeroTable (sub forwardHp1 (forwardExpr weightHpAt 1)) = true := by
  decide +kernel
theorem reverseHp0_identity : zeroTable (sub reverseHp0 (reverseExpr weightHpAt 0)) = true := by
  decide +kernel
theorem reverseHp1_identity : zeroTable (sub reverseHp1 (reverseExpr weightHpAt 1)) = true := by
  decide +kernel

theorem forwardH0_quotient :
    zeroTable (sub (mulAffine gap forwardH0Quotient) forwardH0) = true := by
  decide +kernel
theorem forwardH1_quotient :
    zeroTable (sub (mulAffine gap forwardH1Quotient) forwardH1) = true := by
  decide +kernel
theorem reverseH0_quotient :
    zeroTable (sub (mulAffine gap reverseH0Quotient) reverseH0) = true := by
  decide +kernel
theorem reverseH1_quotient :
    zeroTable (sub (mulAffine gap reverseH1Quotient) reverseH1) = true := by
  decide +kernel
theorem forwardHp0_quotient :
    zeroTable (sub (mulAffine gap forwardHp0Quotient) forwardHp0) = true := by
  decide +kernel
theorem forwardHp1_quotient :
    zeroTable (sub (mulAffine gap forwardHp1Quotient) forwardHp1) = true := by
  decide +kernel
theorem reverseHp0_quotient :
    zeroTable (sub (mulAffine gap reverseHp0Quotient) reverseHp0) = true := by
  decide +kernel
theorem reverseHp1_quotient :
    zeroTable (sub (mulAffine gap reverseHp1Quotient) reverseHp1) = true := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
