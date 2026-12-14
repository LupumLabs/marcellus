import Max.Whitney.WhitneyDiamondLedgerData

/-!
# Diamond ledger read and coarse checks

Kernel checks of identities among the literal read and coarse basis tables of
`WhitneyDiamondLedgerData`. `proofs/whitney-diamond-ledger-tables.py` rebuilds
those tables from the diamond geometry. Lean checks the identities, not the
geometry.
-/

namespace Max.WhitneyDiamondLedgerData

open Matrix

set_option autoImplicit false

/-- The read coefficients reproduce the load table. -/
theorem representative_load : representativeᵀ * mass0 = Matrix.of fun _ j => load j := by
  decide +kernel

/-- The coarse basis of mesh `k` and the coarse basis of mesh 0 have zero distance Gram, for
`k = 1, 2, 3`, with mesh `k` to mesh 0 cross Grams `step0`, `startSecondᵀ` and `step3ᵀ`. -/
theorem coarse_agree :
    coarse1ᵀ * mass1 * coarse1 - coarse1ᵀ * step0 * coarse0 - coarse0ᵀ * step0ᵀ * coarse1 +
        coarse0ᵀ * mass0 * coarse0 = 0 ∧
      coarse2ᵀ * mass2 * coarse2 - coarse2ᵀ * startSecondᵀ * coarse0 -
          coarse0ᵀ * startSecond * coarse2 + coarse0ᵀ * mass0 * coarse0 = 0 ∧
      coarse3ᵀ * mass3 * coarse3 - coarse3ᵀ * step3ᵀ * coarse0 - coarse0ᵀ * step3 * coarse3 +
        coarse0ᵀ * mass0 * coarse0 = 0 := by
  decide +kernel

end Max.WhitneyDiamondLedgerData
