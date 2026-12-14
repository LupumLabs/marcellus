import Max.Whitney.WhitneyDriftTableData

/-!
# Whitney nine-square load solution checks

Kernel checks that `loadSolution` solves the full mass system for the load and
splits as the representative plus registered or intersection combinations,
among the literal nine-square tables of `WhitneyDriftTableData`.
`proofs/whitney-drift-tables.py` rebuilds those tables from the mesh geometry.
Lean checks the identities, not the geometry.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

theorem load_solution : fullMass * loadSolution = fullLoad := by
  decide +kernel

theorem registered_split :
    exteriorRepresentative + registeredBasis * registeredWitness = loadSolution := by
  decide +kernel

theorem intersection_split :
    exteriorRepresentative + intersectionBasis * intersectionWitness = loadSolution := by
  decide +kernel

end Max.WhitneyDriftTableChecks
