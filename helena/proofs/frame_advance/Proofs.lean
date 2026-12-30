import Source.Funs

/-!
Theorems about the unchanged function generated from the production integer
admission leaf. These equations cover arithmetic and ordinary admission only;
they do not model the cursor borrow, its consuming commit, or GPU effects.
-/

namespace Helena.FrameAdvance

open Aeneas Aeneas.Std Result WP
open HelenaFrameAdvanceSource

/-- A positive prefix fits inside the remaining half-open frame range. -/
def Admitted (position limit count : U64) : Prop :=
  0 < count.val ∧ position.val ≤ limit.val ∧ count.val ≤ limit.val - position.val

/-- Every input returns normally; success has the exact mathematical endpoint. -/
theorem bounded_end_spec (position limit count : U64) :
    ∃ result, bounded_end position limit count = ok result ∧
      match result with
      | none => ¬Admitted position limit count
      | some next => Admitted position limit count ∧ next.val = position.val + count.val := by
  by_cases zero : count = 0#u64
  · refine ⟨none, by simp [bounded_end, zero], ?_⟩
    simp [Admitted, zero]
  by_cases backward : position > limit
  · refine ⟨none, by simp [bounded_end, zero, backward], ?_⟩
    intro admitted
    have ordered := admitted.2.1
    scalar_tac
  have ordered : position.val ≤ limit.val := by scalar_tac
  obtain ⟨remaining, subtracts, remaining_value, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := limit) (y := position) ordered)
  by_cases exceeds : count > remaining
  · refine ⟨none, by
      simp only [bounded_end, if_neg zero, if_neg backward, subtracts, bind_tc_ok,
        if_pos exceeds], ?_⟩
    intro admitted
    have fits := admitted.2.2
    scalar_tac
  have fits : count.val ≤ limit.val - position.val := by scalar_tac
  have positive : 0 < count.val := by scalar_tac
  obtain ⟨next, adds, next_value⟩ := spec_imp_exists
    (UScalar.add_spec (x := position) (y := count) (by scalar_tac))
  exact ⟨some next, by
    simp only [bounded_end, if_neg zero, if_neg backward, subtracts, bind_tc_ok,
      if_neg exceeds, adds],
    ⟨⟨positive, ordered, fits⟩, next_value⟩⟩

theorem bounded_end_total (position limit count : U64) :
    ∃ result, bounded_end position limit count = ok result := by
  obtain ⟨result, returned, _⟩ := bounded_end_spec position limit count
  exact ⟨result, returned⟩

theorem success_iff (position limit count : U64) :
    (∃ next, bounded_end position limit count = ok (some next)) ↔
      Admitted position limit count := by
  obtain ⟨result, returned, meaning⟩ := bounded_end_spec position limit count
  cases result with
  | none => simp [returned, meaning]
  | some next => simp [returned, meaning.1]

theorem refusal_iff (position limit count : U64) :
    bounded_end position limit count = ok none ↔ ¬Admitted position limit count := by
  obtain ⟨result, returned, meaning⟩ := bounded_end_spec position limit count
  cases result with
  | none => simp [returned, meaning]
  | some next => simp [returned, meaning.1]

theorem returned_endpoint {position limit count next : U64}
    (returned : bounded_end position limit count = ok (some next)) :
    next.val = position.val + count.val ∧ position.val < next.val ∧ next.val ≤ limit.val := by
  obtain ⟨result, actual, meaning⟩ := bounded_end_spec position limit count
  rw [returned] at actual
  cases actual
  have positive := meaning.1.1
  have ordered := meaning.1.2.1
  have fits := meaning.1.2.2
  exact ⟨meaning.2, by omega, by omega⟩

/-- Two actual admitted returns accumulate counts without resetting the origin. -/
theorem two_prefixes_exact {position limit first second middle next : U64}
    (one : bounded_end position limit first = ok (some middle))
    (two : bounded_end middle limit second = ok (some next)) :
    next.val = position.val + first.val + second.val ∧ next.val ≤ limit.val := by
  have first_endpoint := returned_endpoint one
  have second_endpoint := returned_endpoint two
  exact ⟨by omega, second_endpoint.2.2⟩

end Helena.FrameAdvance

/-- info: 'Helena.FrameAdvance.bounded_end_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.bounded_end_spec
/-- info: 'Helena.FrameAdvance.bounded_end_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.bounded_end_total
/-- info: 'Helena.FrameAdvance.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.success_iff
/-- info: 'Helena.FrameAdvance.refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.refusal_iff
/-- info: 'Helena.FrameAdvance.returned_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.returned_endpoint
/-- info: 'Helena.FrameAdvance.two_prefixes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Helena.FrameAdvance.two_prefixes_exact
