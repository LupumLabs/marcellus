import Max.Whitney.WhitneyDriftSolutionChecks

/-!
# Whitney nine-square residual checks

Kernel checks of the mass orthogonal residual among the literal nine-square
tables of `WhitneyDriftTableData`, using the load solution checks of
`WhitneyDriftSolutionChecks`.
`proofs/whitney-drift-tables.py` rebuilds those tables from the mesh geometry.
Lean checks the identities, not the geometry. Nested products are split
through the literal intermediate table `massRepresentative`.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

private theorem mass_representative : fullMass * exteriorRepresentative = massRepresentative := by
  decide +kernel

private theorem registered_orthogonal : registeredBasisᵀ * massRepresentative = 0 := by
  decide +kernel

private theorem intersection_orthogonal : intersectionBasisᵀ * massRepresentative = 0 := by
  decide +kernel

/-- The representative plus a combination of the registered columns solves the
full mass system for the load, and the representative is mass orthogonal to
the registered columns. -/
theorem registered_residual :
    fullMass * (exteriorRepresentative + registeredBasis * registeredWitness) = fullLoad ∧
      registeredBasisᵀ * fullMass * exteriorRepresentative = 0 := by
  refine ⟨by rw [registered_split, load_solution], ?_⟩
  rw [Matrix.mul_assoc, mass_representative, registered_orthogonal]

/-- The same residual statement for the intersection columns. -/
theorem intersection_residual :
    fullMass * (exteriorRepresentative + intersectionBasis * intersectionWitness) = fullLoad ∧
      intersectionBasisᵀ * fullMass * exteriorRepresentative = 0 := by
  refine ⟨by rw [intersection_split, load_solution], ?_⟩
  rw [Matrix.mul_assoc, mass_representative, intersection_orthogonal]

/-- The representative has squared mass norm `1/5544`. -/
theorem exterior_eta_squared :
    (exteriorRepresentativeᵀ * fullMass * exteriorRepresentative) 0 0 = 1 / 5544 := by
  rw [Matrix.mul_assoc, mass_representative]
  decide +kernel

end Max.WhitneyDriftTableChecks
