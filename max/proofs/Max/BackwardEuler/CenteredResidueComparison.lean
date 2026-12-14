import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Deterministic modular comparison of integers

Modular replay compares fully cleared integer expressions. Each residue check
uses the same clearing factors. For signed replay the natural witness magnitude is
included in the bound on the difference between the cleared value and the claim.
-/

namespace Max.CenteredResidueComparison

open scoped BigOperators

variable {ι : Type*}

/-- Agreement at every index makes the product divide the difference. An integer
multiple of the product with smaller magnitude must be zero. -/
theorem eq_of_residue_agreement (indices : Finset ι) (modulus : ι → ℕ)
    {actual claimed : ℤ}
    (coprime : (indices : Set ι).Pairwise fun i j => Nat.Coprime (modulus i) (modulus j))
    (residues : ∀ i ∈ indices, actual ≡ claimed [ZMOD (modulus i : ℤ)])
    (bound : (actual - claimed).natAbs < ∏ i ∈ indices, modulus i) :
    actual = claimed := by
  have multiple : ((∏ i ∈ indices, modulus i : ℕ) : ℤ) ∣ actual - claimed := by
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj different
      exact (coprime hi hj different).isCoprime
    · intro i hi
      exact (residues i hi).symm.dvd
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs multiple
    (by simpa only [Int.natAbs_natCast] using bound))

/-- Within a common centered magnitude bound, residue agreement is unique when the
product exceeds twice that bound. -/
theorem centered_eq_of_residue_agreement (indices : Finset ι) (modulus : ι → ℕ)
    {actual claimed : ℤ} {bound : ℕ}
    (coprime : (indices : Set ι).Pairwise fun i j => Nat.Coprime (modulus i) (modulus j))
    (residues : ∀ i ∈ indices, actual ≡ claimed [ZMOD (modulus i : ℤ)])
    (actualBound : actual.natAbs ≤ bound) (claimedBound : claimed.natAbs ≤ bound)
    (productBound : 2 * bound < ∏ i ∈ indices, modulus i) : actual = claimed := by
  apply eq_of_residue_agreement indices modulus coprime residues
  calc
    (actual - claimed).natAbs ≤ actual.natAbs + claimed.natAbs := Int.natAbs_sub_le _ _
    _ ≤ 2 * bound := by simpa only [two_mul] using Nat.add_le_add actualBound claimedBound
    _ < ∏ i ∈ indices, modulus i := productBound

/-- A signed upper witness certifies both the value `-magnitude` and nonpositivity.
The residue product must exceed the bound on `discrepancy + magnitude`. -/
theorem signed_upper_of_residue_agreement (indices : Finset ι) (modulus : ι → ℕ)
    {discrepancy : ℤ} {bound magnitude : ℕ}
    (coprime : (indices : Set ι).Pairwise fun i j => Nat.Coprime (modulus i) (modulus j))
    (residues : ∀ i ∈ indices, discrepancy ≡ -(magnitude : ℤ) [ZMOD (modulus i : ℤ)])
    (discrepancyBound : discrepancy.natAbs ≤ bound)
    (productBound : bound + magnitude < ∏ i ∈ indices, modulus i) :
    discrepancy = -(magnitude : ℤ) ∧ discrepancy ≤ 0 := by
  have combinedBound : (discrepancy + (magnitude : ℤ)).natAbs ≤ bound + magnitude := by
    calc
      (discrepancy + (magnitude : ℤ)).natAbs ≤ discrepancy.natAbs + magnitude := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_add_le discrepancy (magnitude : ℤ)
      _ ≤ bound + magnitude := Nat.add_le_add_right discrepancyBound magnitude
  have equality := eq_of_residue_agreement indices modulus coprime residues
    (by simpa only [sub_neg_eq_add] using combinedBound.trans_lt productBound)
  refine ⟨equality, ?_⟩
  rw [equality]
  exact neg_nonpos.mpr (Int.natCast_nonneg magnitude)

/-- A signed strict lower witness certifies the literal positive value `magnitude`.
The residue product must exceed the bound on `discrepancy - magnitude`. -/
theorem signed_strict_lower_of_residue_agreement (indices : Finset ι) (modulus : ι → ℕ)
    {discrepancy : ℤ} {bound magnitude : ℕ}
    (coprime : (indices : Set ι).Pairwise fun i j => Nat.Coprime (modulus i) (modulus j))
    (residues : ∀ i ∈ indices, discrepancy ≡ (magnitude : ℤ) [ZMOD (modulus i : ℤ)])
    (discrepancyBound : discrepancy.natAbs ≤ bound) (positive : 0 < magnitude)
    (productBound : bound + magnitude < ∏ i ∈ indices, modulus i) :
    discrepancy = (magnitude : ℤ) ∧ 0 < discrepancy := by
  have combinedBound : (discrepancy - (magnitude : ℤ)).natAbs ≤ bound + magnitude := by
    calc
      (discrepancy - (magnitude : ℤ)).natAbs ≤ discrepancy.natAbs + magnitude := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le discrepancy (magnitude : ℤ)
      _ ≤ bound + magnitude := Nat.add_le_add_right discrepancyBound magnitude
  have equality := eq_of_residue_agreement indices modulus coprime residues
    (combinedBound.trans_lt productBound)
  refine ⟨equality, ?_⟩
  rw [equality]
  exact Int.ofNat_lt.mpr positive

/-- Modulo five the false upper witness `-4` agrees with the positive target `1`.
The combined discrepancy already equals the modulus even though the target is small. -/
theorem target_bound_alone_counterexample :
    (1 : ℤ) ≡ -4 [ZMOD 5] ∧ 2 * (1 : ℤ).natAbs < 5 ∧
      (1 + 4 : ℤ).natAbs = 5 ∧ ¬ (1 : ℤ) ≤ 0 := by
  decide

/-- Counting modulus five twice would give a product larger than the nonzero
difference. Both residue checks succeed and the pairwise coprimality check fails. -/
theorem repeated_modulus_counterexample :
    let indices : Finset Bool := {false, true}
    let modulus : Bool → ℕ := fun _ => 5
    (∀ i ∈ indices, (5 : ℤ) ≡ 0 [ZMOD (modulus i : ℤ)]) ∧
      (5 - 0 : ℤ).natAbs < (∏ i ∈ indices, modulus i) ∧ (5 : ℤ) ≠ 0 ∧
      ¬ (indices : Set Bool).Pairwise (fun i j => Nat.Coprime (modulus i) (modulus j)) := by
  dsimp only
  refine ⟨fun _ _ => by decide, ?_, by decide, ?_⟩
  · rw [Finset.prod_insert (by simp), Finset.prod_singleton]
    decide
  · intro coprime
    have repeated : Nat.Coprime 5 5 := coprime (x := false) (y := true)
      (by simp) (by simp) (by decide)
    exact (by decide : ¬ Nat.Coprime 5 5) repeated

end Max.CenteredResidueComparison

/-- info: 'Max.CenteredResidueComparison.eq_of_residue_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CenteredResidueComparison.eq_of_residue_agreement

/-- info: 'Max.CenteredResidueComparison.centered_eq_of_residue_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CenteredResidueComparison.centered_eq_of_residue_agreement

/-- info: 'Max.CenteredResidueComparison.signed_upper_of_residue_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CenteredResidueComparison.signed_upper_of_residue_agreement

/-- info: 'Max.CenteredResidueComparison.signed_strict_lower_of_residue_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CenteredResidueComparison.signed_strict_lower_of_residue_agreement
