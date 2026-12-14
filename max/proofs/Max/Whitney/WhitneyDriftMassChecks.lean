import Max.Whitney.WhitneyDriftTableData

/-!
# Whitney nine-square mass checks

Kernel checks of symmetry and diagonal dominance for the literal nine-square
mass of `WhitneyDriftTableData`. `proofs/whitney-drift-tables.py` rebuilds that
table from the mesh geometry. Lean checks the identities, not the geometry.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

theorem full_mass_symmetric : fullMassᵀ = fullMass := by
  decide +kernel

/-- Each diagonal entry exceeds the absolute row sum off the diagonal by at least `1/6`. -/
theorem full_mass_dominant :
    ∀ i, ∑ j, (if i = j then 0 else |fullMass i j|) + 1 / 6 ≤ fullMass i i := by
  decide +kernel

end Max.WhitneyDriftTableChecks
