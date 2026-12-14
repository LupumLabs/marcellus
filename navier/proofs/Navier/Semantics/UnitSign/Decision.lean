import Navier.Semantics.UnitSign.Decision.Integer
import Navier.Semantics.UnitSign.Decision.Ledger
import Navier.Semantics.UnitSign.Decision.Search

/-! The decision trichotomy. For each claim and every `p : ℚ[X]` exactly one of two kinds of
evidence exists: a valid certificate of the claim's shape (`Certificate.Valid`, with
`PositiveShape` or `FirstContactShape` as in `Language`) or a valid refutation
(`Decision.Refutation`). Existence uses the two completeness results, T6 for certificates
and D4 for refutations; exclusion uses the two soundness results. Neither language is
enumerated or decided by a program here. -/

namespace Navier.Semantics.UnitSign

open Polynomial Decision

set_option autoImplicit false

noncomputable section

/-- Claim `Nonnegative` is decided by a certificate or a refutation. -/
theorem nonnegative_decided (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p) ∨ ∃ r : Refutation, r.RefutesNonnegative p := by
  by_cases h : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p
  · exact Or.inl ((nonnegative_iff p).mpr h)
  · exact Or.inr ((nonnegative_refutation_iff p).mpr h)

/-- Claim `Nonnegative`: never both. -/
theorem nonnegative_exclusive (p : ℚ[X]) :
    ¬ ((∃ c : Certificate, c.Valid p) ∧ ∃ r : Refutation, r.RefutesNonnegative p) := by
  rintro ⟨hc, hr⟩
  exact (nonnegative_refutation_iff p).mp hr ((nonnegative_iff p).mp hc)

/-- Claim `Positive` is decided by a certificate or a refutation. -/
theorem positive_decided (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p ∧ c.PositiveShape) ∨
      ∃ r : Refutation, r.RefutesPositive p := by
  by_cases h : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p
  · exact Or.inl ((positive_iff p).mpr h)
  · exact Or.inr ((positive_refutation_iff p).mpr h)

/-- Claim `Positive`: never both. -/
theorem positive_exclusive (p : ℚ[X]) :
    ¬ ((∃ c : Certificate, c.Valid p ∧ c.PositiveShape) ∧
      ∃ r : Refutation, r.RefutesPositive p) := by
  rintro ⟨hc, hr⟩
  exact (positive_refutation_iff p).mp hr ((positive_iff p).mp hc)

/-- Claim `FirstContact` is decided by a certificate or a refutation. -/
theorem firstContact_decided (p : ℚ[X]) :
    (∃ c : Certificate, c.Valid p ∧ c.FirstContactShape) ∨
      ∃ r : Refutation, r.RefutesFirstContact p := by
  by_cases h : (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0
  · exact Or.inl ((firstContact_iff p).mpr h)
  · exact Or.inr ((firstContact_refutation_iff p).mpr h)

/-- Claim `FirstContact`: never both. -/
theorem firstContact_exclusive (p : ℚ[X]) :
    ¬ ((∃ c : Certificate, c.Valid p ∧ c.FirstContactShape) ∧
      ∃ r : Refutation, r.RefutesFirstContact p) := by
  rintro ⟨hc, hr⟩
  exact (firstContact_refutation_iff p).mp hr ((firstContact_iff p).mp hc)

/-- The zero polynomial: the point `0` refutes `Positive` and `FirstContact`; `Nonnegative`
holds and has no refutation. -/
theorem zero_decided :
    (Refutation.point 0).RefutesPositive 0 ∧ (Refutation.point 0).RefutesFirstContact 0 ∧
      ¬ ∃ r : Refutation, r.RefutesNonnegative 0 := by
  refine ⟨⟨le_rfl, zero_le_one, by simp⟩, ⟨le_rfl, zero_le_one, Or.inl ⟨zero_lt_one, by simp⟩⟩,
    fun h => (nonnegative_refutation_iff 0).mp h (fun u _ => by simp)⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.nonnegative_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_decided

/-- info: 'Navier.Semantics.UnitSign.nonnegative_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.nonnegative_exclusive

/-- info: 'Navier.Semantics.UnitSign.positive_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_decided

/-- info: 'Navier.Semantics.UnitSign.positive_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.positive_exclusive

/-- info: 'Navier.Semantics.UnitSign.firstContact_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_decided

/-- info: 'Navier.Semantics.UnitSign.firstContact_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.firstContact_exclusive

/-- info: 'Navier.Semantics.UnitSign.zero_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.zero_decided
