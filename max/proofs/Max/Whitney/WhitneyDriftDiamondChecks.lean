import Max.Whitney.WhitneyDriftTableData

/-!
# Whitney diamond table checks

Kernel checks of identities among the literal diamond tables of
`WhitneyDriftTableData`. `proofs/whitney-drift-tables.py` rebuilds those
tables from the diamond geometry. Lean checks the identities, not the geometry.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

/-- The representative plus a combination of the common columns solves the
diamond mass system for the load, and the representative is mass orthogonal to
the common columns. -/
theorem diamond_residual :
    diamondMass * (diamondRepresentative + diamondCommon * diamondWitness) = diamondLoad ∧
      diamondCommonᵀ * diamondMass * diamondRepresentative = 0 := by
  decide +kernel

/-- The representative has squared mass norm `17/1152`. -/
theorem diamond_eta_squared :
    (diamondRepresentativeᵀ * diamondMass * diamondRepresentative) 0 0 = 17 / 1152 := by
  decide +kernel

theorem diamond_mass_symmetric : diamondMassᵀ = diamondMass := by
  decide +kernel

/-- Each diagonal entry exceeds the absolute row sum off the diagonal by at least `1/6`. -/
theorem diamond_mass_dominant :
    ∀ i, ∑ j, (if i = j then 0 else |diamondMass i j|) + 1 / 6 ≤ diamondMass i i := by
  decide +kernel

end Max.WhitneyDriftTableChecks
