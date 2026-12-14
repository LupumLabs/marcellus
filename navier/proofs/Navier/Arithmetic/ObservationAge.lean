import Navier.Arithmetic.Subtract

/-! Exact nonnegative packet age at an accumulated observation cut. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic.ObservationAge

theorem age_since_spec (now cut : reference.history.ElapsedTime) :
    reference.history.delay.ElapsedTime.age_since now cut ⦃ returned =>
      match returned with
      | none => denote now < denote cut
      | some age => denote cut ≤ denote now ∧ denote age + denote cut = denote now ⦄ := by
  obtain ⟨order, compared, arithmetic⟩ := spec_imp_exists (compare_spec now cut)
  change Ordered (denote now) (denote cut) order at arithmetic
  cases order with
  | lt =>
    change denote now < denote cut at arithmetic
    simpa only [reference.history.delay.ElapsedTime.age_since, compared, bind_tc_ok,
      ↓reduceIte, spec_ok] using arithmetic
  | eq =>
    have ordered : denote cut ≤ denote now := by exact Nat.le_of_eq arithmetic.symm
    obtain ⟨age, subtracted, difference⟩ := spec_imp_exists (subtract_exact now cut ordered)
    simp only [reference.history.delay.ElapsedTime.age_since, compared, bind_tc_ok,
      Bool.false_eq_true, ↓reduceIte, clone_spec, subtracted, spec_ok]
    exact ⟨ordered, difference⟩
  | gt =>
    have ordered : denote cut ≤ denote now := Nat.le_of_lt arithmetic
    obtain ⟨age, subtracted, difference⟩ := spec_imp_exists (subtract_exact now cut ordered)
    simp only [reference.history.delay.ElapsedTime.age_since, compared, bind_tc_ok,
      Bool.false_eq_true, ↓reduceIte, clone_spec, subtracted, spec_ok]
    exact ⟨ordered, difference⟩

theorem same_cut_zero (cut : reference.history.ElapsedTime) :
    ∃ age, reference.history.delay.ElapsedTime.age_since cut cut = ok (some age) ∧ denote age = 0 := by
  obtain ⟨returned, called, specification⟩ := spec_imp_exists (age_since_spec cut cut)
  cases returned with
  | none => omega
  | some age =>
    have exact_age := specification.2
    exact ⟨age, called, by omega⟩

theorem unavailable_iff (now cut : reference.history.ElapsedTime) :
    reference.history.delay.ElapsedTime.age_since now cut = ok none ↔ denote now < denote cut := by
  obtain ⟨returned, called, specification⟩ := spec_imp_exists (age_since_spec now cut)
  constructor
  · intro unavailable
    have same := Result.ok.inj (called.symm.trans unavailable)
    rw [same] at specification
    exact specification
  · intro future
    cases returned with
    | none => exact called
    | some age =>
      have ordered := specification.1
      omega

end Navier.SourceProofs.Arithmetic.ObservationAge

/-- info: 'Navier.SourceProofs.Arithmetic.ObservationAge.age_since_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ObservationAge.age_since_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ObservationAge.same_cut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ObservationAge.same_cut_zero

/-- info: 'Navier.SourceProofs.Arithmetic.ObservationAge.unavailable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ObservationAge.unavailable_iff
