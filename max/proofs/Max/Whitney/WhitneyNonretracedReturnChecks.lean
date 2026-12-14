import Max.Whitney.WhitneyDriftTableData

/-!
# Whitney nonretraced return: literal table checks

The closed word A → F → G → A on the standalone unit square, with the literal
template A and fan tables of `WhitneyDriftTableData`.
`proofs/whitney-drift-tables.py` rebuilds those tables from the square
geometry. Each step solves the target mass system against the cross Gram with
target rows and source columns. Lean checks the three solves by multiplication,
their uniqueness through left inverses, and one entry of the mass skew of the
return. Lean checks the identities, not the geometry.
-/

namespace Max.WhitneyNonretracedReturnChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

theorem solve_F : fanMassF * solveF = crossFA := by
  decide +kernel

theorem solve_G : fanMassG * solveG = crossGF * solveF := by
  decide +kernel

theorem solve_return : squareMassA * returnMap = crossAG * solveG := by
  decide +kernel

theorem inverse_F : inverseF * fanMassF = 1 := by
  decide +kernel

theorem inverse_G : inverseG * fanMassG = 1 := by
  decide +kernel

theorem inverse_A : inverseA * squareMassA = 1 := by
  decide +kernel

private theorem cancel_left {m n : ℕ} {M N : Matrix (Fin m) (Fin m) ℚ} (left : N * M = 1)
    {X Y : Matrix (Fin m) (Fin n) ℚ} (same : M * X = M * Y) : X = Y := by
  calc
    X = N * M * X := by rw [left, Matrix.one_mul]
    _ = N * (M * Y) := by rw [Matrix.mul_assoc, same]
    _ = Y := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]

/-- If `fanMassF * transferF = crossFA`, `fanMassG * transferG = crossGF * transferF`
and `squareMassA * other = crossAG * transferG`, then `other = returnMap`. -/
theorem return_unique (transferF transferG : Matrix (Fin 8) (Fin 5) ℚ)
    (other : Matrix (Fin 5) (Fin 5) ℚ)
    (stepF : fanMassF * transferF = crossFA)
    (stepG : fanMassG * transferG = crossGF * transferF)
    (stepA : squareMassA * other = crossAG * transferG) :
    other = returnMap := by
  have sameF : transferF = solveF := cancel_left inverse_F (stepF.trans solve_F.symm)
  subst sameF
  have sameG : transferG = solveG := cancel_left inverse_G (stepG.trans solve_G.symm)
  subst sameG
  exact cancel_left inverse_A (stepA.trans solve_return.symm)

/-- The `(0, 1)` entry of `M_A T - Tᵀ M_A`, with `M_A = squareMassA` and
`T = returnMap`. -/
theorem return_skew : (squareMassA * returnMap - returnMapᵀ * squareMassA) 0 1 =
    3866672483526315677125509281036505 / 37921796618513381798332256731199012864 := by
  decide +kernel

theorem return_skew_pos : 0 < (squareMassA * returnMap - returnMapᵀ * squareMassA) 0 1 := by
  rw [return_skew]
  decide +kernel

/-- The tabled return is not self-adjoint in the template A mass. -/
theorem return_not_self_adjoint : squareMassA * returnMap ≠ returnMapᵀ * squareMassA := by
  intro same
  have skew := return_skew_pos
  rw [same, sub_self] at skew
  exact lt_irrefl _ skew

end Max.WhitneyNonretracedReturnChecks

/-- info: 'Max.WhitneyNonretracedReturnChecks.return_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyNonretracedReturnChecks.return_unique

/-- info: 'Max.WhitneyNonretracedReturnChecks.return_skew_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyNonretracedReturnChecks.return_skew_pos
