import Max.Whitney.WhitneyDriftTableData

/-!
# Whitney nine-square section checks

Kernel checks of identities among the literal template A and nine-square
tables of `WhitneyDriftTableData`. `proofs/whitney-drift-tables.py` rebuilds
those tables from the mesh geometry. Lean checks the identities, not the
geometry.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

theorem extension_mass_split : extensionMass = squareMassA + outsideMass := by
  decide +kernel

/-- Full edge indices of the template A edges `(01, 02, 03, 12, 23)`. -/
def patchEdge : Fin 5 → Fin 33 := ![0, 1, 2, 6, 11]

/-- `startSection` is the coordinate injection along `patchEdge`. -/
theorem start_section_eq :
    startSection = Matrix.of fun i j => if i = patchEdge j then 1 else 0 := by
  decide +kernel

private theorem extension_entries :
    ∀ i j, fullMass (patchEdge i) (patchEdge j) = extensionMass i j := by
  decide +kernel

theorem extension_mass_of_section :
    startSectionᵀ * fullMass * startSection = extensionMass := by
  rw [start_section_eq]
  ext i j
  simp only [mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact extension_entries i j

/-- A field of template A mass `1/3` attains the ratio `3` of the
`extensionMass` form to the `squareMassA` form. -/
theorem section_norm_sq_attained :
    let field : Matrix (Fin 5) (Fin 1) ℚ := Matrix.of ![![1], ![0], ![0], ![1], ![0]]
    fieldᵀ * extensionMass * field = 3 • (fieldᵀ * squareMassA * field) ∧
      (fieldᵀ * squareMassA * field) 0 0 = 1 / 3 := by
  dsimp only
  decide +kernel

theorem section_gap_symmetric :
    (3 • squareMassA - extensionMass)ᵀ = 3 • squareMassA - extensionMass := by
  decide +kernel

/-- Each diagonal entry of `3 • squareMassA - extensionMass` is at least the
absolute row sum off the diagonal. -/
theorem section_gap_dominant :
    ∀ i, ∑ j, (if i = j then 0 else |(3 • squareMassA - extensionMass) i j|) ≤
      (3 • squareMassA - extensionMass) i i := by
  decide +kernel

theorem square_mass_symmetric : squareMassAᵀ = squareMassA := by
  decide +kernel

/-- Each diagonal entry exceeds the absolute row sum off the diagonal by at least `1/6`. -/
theorem square_mass_dominant :
    ∀ i, ∑ j, (if i = j then 0 else |squareMassA i j|) + 1 / 6 ≤ squareMassA i i := by
  decide +kernel

end Max.WhitneyDriftTableChecks
