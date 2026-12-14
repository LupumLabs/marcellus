import Max.Whitney.WhitneyDiamondLedgerData

/-!
# Diamond ledger return checks

Kernel checks of identities among the literal return, return loss, defect,
witness, and loss factor tables of `WhitneyDiamondLedgerData`. `proofs/whitney-diamond-ledger-tables.py` rebuilds
those tables from the diamond geometry. Lean checks the identities, not the
geometry.
-/

namespace Max.WhitneyDiamondLedgerData

open Matrix

set_option autoImplicit false

theorem return_loss : mass0 - returnMapᵀ * mass0 * returnMap = returnLoss := by
  decide +kernel

theorem return_defect : load ᵥ* returnMap - load = returnDefect := by
  decide +kernel

theorem return_witness : returnWitness ᵥ* returnLoss = returnDefect := by
  decide +kernel

theorem return_value : returnDefect ⬝ᵥ returnWitness = sharpCoefficient := by
  decide +kernel

theorem return_factor : lossFactorᵀ * diagonal lossWeights * lossFactor = returnLoss := by
  decide +kernel

theorem lossWeights_nonneg : ∀ i, 0 ≤ lossWeights i := by
  decide +kernel

theorem returnLoss_symm : returnLossᵀ = returnLoss := by
  decide +kernel

end Max.WhitneyDiamondLedgerData
