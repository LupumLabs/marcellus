import Max.Whitney.WhitneyDiamondLedgerData

/-!
# Diamond ledger transfer checks

Kernel checks that the literal step transfers of `WhitneyDiamondLedgerData`
solve their normal equations and compose to the literal return, and of one
entry of the mass skew of the return. `proofs/whitney-diamond-ledger-tables.py`
rebuilds those tables from the diamond geometry. Lean checks the identities,
not the geometry.
-/

namespace Max.WhitneyDiamondLedgerData

open Matrix

set_option autoImplicit false

/-- Each transfer solves the normal equations of its step. -/
theorem transfer_checks :
    transfer0ᵀ * mass1 = step0ᵀ ∧ transfer1ᵀ * mass2 = step1ᵀ ∧
      transfer2ᵀ * mass3 = step2ᵀ ∧ transfer3ᵀ * mass0 = step3ᵀ := by
  decide +kernel

theorem return_product : transfer3 * transfer2 * transfer1 * transfer0 = returnMap := by
  decide +kernel

theorem return_skew : (mass0 * returnMap - returnMapᵀ * mass0) 0 4 = -12354048 / 70887928897 := by
  decide +kernel

end Max.WhitneyDiamondLedgerData
