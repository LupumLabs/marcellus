import Navier.Arithmetic.Addition

/-! Transactional cumulative sums retain only exact success or typed capacity refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem checked_sum_spec {N : Std.Usize} (left right : reference.Register N)
    (quantity : reference.history.HistoryQuantity) :
    reference.history.checked_sum left right quantity ⦃ returned =>
      match returned with
      | .Ok result => denote result = denote left + denote right ∧
          denote left + denote right < radix ^ N.val
      | .Err error => error = .Capacity quantity ∧
          radix ^ N.val ≤ denote left + denote right ⦄ := by
  obtain ⟨⟨carry, result⟩, called, arithmetic⟩ :=
    spec_imp_exists (overflowing_add_spec left right)
  have bounded := denote_bound result
  have returned : reference.history.checked_sum left right quantity =
      ok (if carry then .Err (.Capacity quantity) else .Ok result) := by
    unfold reference.history.checked_sum
    rw [clone_spec, bind_tc_ok, called, bind_tc_ok]
    cases carry <;> rfl
  rw [returned]
  cases carry with
  | false =>
    simp only [Bool.toNat_false, zero_mul, Nat.add_zero] at arithmetic
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨arithmetic, arithmetic ▸ bounded⟩
  | true =>
    simp only [Bool.toNat_true, one_mul] at arithmetic
    simp only [↓reduceIte, spec_ok]
    exact ⟨True.intro, arithmetic ▸ Nat.le_add_left (radix ^ N.val) (denote result)⟩

theorem checked_sum_success {N : Std.Usize} (left right : reference.Register N)
    (quantity : reference.history.HistoryQuantity)
    (fits : denote left + denote right < radix ^ N.val) :
    ∃ result, reference.history.checked_sum left right quantity = ok (.Ok result) ∧
      denote result = denote left + denote right := by
  obtain ⟨result, called, sound⟩ := spec_imp_exists (checked_sum_spec left right quantity)
  cases result with
  | Ok result => exact ⟨result, called, sound.1⟩
  | Err error => simp only at sound; omega

theorem checked_sum_refusal {N : Std.Usize} (left right : reference.Register N)
    (quantity : reference.history.HistoryQuantity)
    (exhausted : radix ^ N.val ≤ denote left + denote right) :
    reference.history.checked_sum left right quantity = ok (.Err (.Capacity quantity)) := by
  obtain ⟨result, called, sound⟩ := spec_imp_exists (checked_sum_spec left right quantity)
  cases result with
  | Ok result => simp only at sound; omega
  | Err error => simpa only [sound.1] using called

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.checked_sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.checked_sum_spec

/-- info: 'Navier.SourceProofs.Arithmetic.checked_sum_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.checked_sum_success

/-- info: 'Navier.SourceProofs.Arithmetic.checked_sum_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.checked_sum_refusal
