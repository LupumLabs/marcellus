import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Max.Whitney.WhitneyDriftDiamondChecks
import Max.Whitney.WhitneyDriftMassChecks
import Max.Whitney.WhitneyDriftResidualChecks
import Max.Whitney.WhitneyDriftSectionChecks

/-!
# Whitney drift table checks

`proofs/whitney-drift-tables.py` rebuilds the literal tables of
`WhitneyDriftTableData` in exact rational arithmetic from the stated geometry
and checks that module byte for byte with `--check-lean`. Lean checks only the
stated identities among the literal tables, not the geometry. The identities
are split over `WhitneyDriftDiamondChecks`, `WhitneyDriftSectionChecks`,
`WhitneyDriftMassChecks`, `WhitneyDriftSolutionChecks` and
`WhitneyDriftResidualChecks`, which import no positive semidefinite theory, so
that each build process runs only a few kernel checks. This module
turns their symmetry and diagonal dominance checks into positive semidefinite
lower bounds.
-/

namespace Max.WhitneyDriftTableChecks

open Matrix Max.WhitneyDriftTableData

set_option autoImplicit false

/-- A symmetric rational matrix whose diagonal entries dominate the absolute
values of the other entries in their rows is positive semidefinite. -/
private theorem posSemidef_of_dominant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (symmetric : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if i = j then 0 else |A i j|) ≤ A i i) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symmetric
  let B : Fin n → Fin n → ℚ := fun i j => if i = j then 0 else |A i j|
  have entry_symm (i j : Fin n) : A j i = A i j := by
    rw [← transpose_apply A i j, symmetric]
  have B_symm (i j : Fin n) : B j i = B i j := by
    simp only [B, eq_comm, entry_symm]
  have pointwise (i j : Fin n) :
      (if i = j then A i i * x i ^ 2 else 0) - B i j * x i ^ 2 / 2 - B i j * x j ^ 2 / 2 ≤
        x i * (A i j * x j) := by
    by_cases same : i = j
    · subst same
      simp only [B, if_true]
      ring_nf
      exact le_rfl
    · simp only [B, same, if_false]
      have lower : -(|A i j| * |x i * x j|) ≤ A i j * (x i * x j) := by
        rw [← abs_mul]
        exact neg_abs_le _
      have product : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
        rw [abs_mul]
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith only [lower, product, abs_nonneg (A i j)]
  have swap : ∑ i, ∑ j, B i j * x j ^ 2 / 2 = ∑ i, ∑ j, B i j * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [B_symm]
  calc
    (0 : ℚ) ≤ ∑ i, x i ^ 2 * (A i i - ∑ j, B i j) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dominant i))
    _ = ∑ i, ∑ j, ((if i = j then A i i * x i ^ 2 else 0) - B i j * x i ^ 2 / 2 -
          B i j * x j ^ 2 / 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, swap,
        mul_sub, Finset.mul_sum]
      have half : ∑ i, ∑ j, B i j * x i ^ 2 / 2 = (∑ i, ∑ j, x i ^ 2 * B i j) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      have diagonal_terms : ∑ i, A i i * x i ^ 2 = ∑ i, x i ^ 2 * A i i :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [half, diagonal_terms]
      ring
    _ ≤ ∑ i, ∑ j, x i * (A i j * x j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise i j
    _ = star x ⬝ᵥ (A *ᵥ x) := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]

/-- Subtracting `c` from the diagonal keeps symmetry and leaves the dominance
margin reduced by `c`. -/
private theorem posSemidef_sub_of_dominant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (c : ℚ)
    (symmetric : Aᵀ = A)
    (dominant : ∀ i, ∑ j, (if i = j then 0 else |A i j|) + c ≤ A i i) :
    (A - c • (1 : Matrix (Fin n) (Fin n) ℚ)).PosSemidef := by
  apply posSemidef_of_dominant
  · rw [transpose_sub, transpose_smul, transpose_one, symmetric]
  · intro i
    have offDiagonal : ∑ j, (if i = j then 0 else |(A - c • (1 : Matrix (Fin n) (Fin n) ℚ)) i j|) =
        ∑ j, (if i = j then 0 else |A i j|) :=
      Finset.sum_congr rfl fun j _ => by
        by_cases same : i = j
        · simp only [same, if_true]
        · simp only [same, if_false, sub_apply, smul_apply, one_apply_ne same, smul_eq_mul,
            mul_zero, sub_zero]
    rw [offDiagonal, sub_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    linarith only [dominant i]

/-- The diamond mass has lower bound `I/6`. -/
theorem diamond_mass_lower :
    (diamondMass - (1 / 6 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ)).PosSemidef :=
  posSemidef_sub_of_dominant _ _ diamond_mass_symmetric diamond_mass_dominant

/-- The template A mass has lower bound `I/6`. -/
theorem square_mass_lower :
    (squareMassA - (1 / 6 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ)).PosSemidef :=
  posSemidef_sub_of_dominant _ _ square_mass_symmetric square_mass_dominant

/-- The `extensionMass` form is at most `3` times the `squareMassA` form. With
`section_norm_sq_attained` and `square_mass_lower`, `3` is the largest ratio of
the two forms on nonzero fields. -/
theorem section_norm_sq_le_three : (3 • squareMassA - extensionMass).PosSemidef :=
  posSemidef_of_dominant _ section_gap_symmetric section_gap_dominant

/-- The nine-square mass has lower bound `I/6`. With `full_mass_lower`,
`registered_residual` makes `exteriorRepresentative` the `fullMass` orthogonal
residual of the load solution from the span of `registeredBasis`, and
`intersection_residual` does the same for `intersectionBasis`. -/
theorem full_mass_lower :
    (fullMass - (1 / 6 : ℚ) • (1 : Matrix (Fin 33) (Fin 33) ℚ)).PosSemidef :=
  posSemidef_sub_of_dominant _ _ full_mass_symmetric full_mass_dominant

end Max.WhitneyDriftTableChecks

/-- info: 'Max.WhitneyDriftTableChecks.diamond_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDriftTableChecks.diamond_residual

/-- info: 'Max.WhitneyDriftTableChecks.section_norm_sq_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDriftTableChecks.section_norm_sq_le_three

/-- info: 'Max.WhitneyDriftTableChecks.full_mass_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDriftTableChecks.full_mass_lower

/-- info: 'Max.WhitneyDriftTableChecks.exterior_eta_squared' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyDriftTableChecks.exterior_eta_squared
