import Navier.Arithmetic.FiniteDecoding

/-! The actual cell-guard decoder admits finite words and preserves refusal context. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.AffineFiniteGuard

theorem decoded_some_eq (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (decoded : binary64.Finite) (called : binary64.Finite.from_bits word = ok (some decoded)) :
    finite word field cell = ok (.Ok decoded) := by
  simp only [finite, called, bind_tc_ok]

theorem decoded_none_eq (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (called : binary64.Finite.from_bits word = ok none) :
    finite word field cell = ok (.Err (.Nonfinite field cell)) := by
  simp only [finite, called, bind_tc_ok]

theorem finite_spec (word : Std.U64) (field : CellGuardField) (cell : Std.Usize) :
    finite word field cell ⦃ returned => match returned with
      | .Ok decoded => FiniteDecoded word decoded
      | .Err error => Word.exponent word = 2047 ∧ error = .Nonfinite field cell ⦄ := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result <;> simp only [finite, called, bind_tc_ok, spec_ok]
  · exact ⟨classified, trivial⟩
  · exact classified

theorem finite_total (word : Std.U64) (field : CellGuardField) (cell : Std.Usize) :
    ∃ returned, finite word field cell = ok returned := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (finite_spec word field cell)
  exact ⟨returned, called⟩

theorem no_runtime_failure (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (error : Aeneas.Std.Error) : finite word field cell ≠ .fail error := by
  obtain ⟨returned, called⟩ := finite_total word field cell
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem no_divergence (word : Std.U64) (field : CellGuardField) (cell : Std.Usize) :
    finite word field cell ≠ .div := by
  obtain ⟨returned, called⟩ := finite_total word field cell
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem finite_admitted (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (admitted : Word.exponent word < 2047) :
    ∃ decoded, finite word field cell = ok (.Ok decoded) ∧ FiniteDecoded word decoded := by
  obtain ⟨returned, called, classified⟩ := spec_imp_exists (finite_spec word field cell)
  cases returned with
  | Ok decoded => exact ⟨decoded, called, classified⟩
  | Err _ => have := classified.1; omega

theorem finite_refused (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (nonfinite : Word.exponent word = 2047) :
    finite word field cell = ok (.Err (.Nonfinite field cell)) :=
  decoded_none_eq word field cell (finite_nonfinite word nonfinite)

theorem decoded_success (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (decoded : binary64.Finite) (called : finite word field cell = ok (.Ok decoded)) :
    FiniteDecoded word decoded := by
  have classified := finite_spec word field cell
  simpa only [called, spec_ok] using classified

theorem finite_success_iff (word : Std.U64) (field : CellGuardField) (cell : Std.Usize) :
    (∃ decoded, finite word field cell = ok (.Ok decoded)) ↔ Word.exponent word < 2047 := by
  constructor
  · rintro ⟨decoded, called⟩
    have admitted := (decoded_success word field cell decoded called).1.1.1
    simpa only [unsigned_exponent] using admitted
  · intro admitted
    obtain ⟨decoded, called, _⟩ := finite_admitted word field cell admitted
    exact ⟨decoded, called⟩

theorem finite_refusal_iff (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (error : CellGuardError) :
    finite word field cell = ok (.Err error) ↔
      Word.exponent word = 2047 ∧ error = .Nonfinite field cell := by
  constructor
  · intro called
    have classified := finite_spec word field cell
    simpa only [called, spec_ok] using classified
  · rintro ⟨nonfinite, rfl⟩
    exact finite_refused word field cell nonfinite

/-- Exact absolute numerator in units of 2^-1074. -/
theorem successful_magnitude (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (decoded : binary64.Finite) (called : finite word field cell = ok (.Ok decoded)) :
    decoded.magnitude.significand.val * 2 ^ decoded.magnitude.shift.val = Word.magnitude word ∧
      decoded.magnitude.significand.val < 2 ^ 53 ∧ decoded.magnitude.shift.val ≤ 2045 := by
  have admitted := decoded_success word field cell decoded called
  exact ⟨admitted.1.2.1.trans (unsigned_magnitude word), admitted.1.2.2⟩

theorem normalized_sign (word : Std.U64) (field : CellGuardField) (cell : Std.Usize)
    (decoded : binary64.Finite) (called : finite word field cell = ok (.Ok decoded)) :
    decoded.negative = decide (word.val / 2 ^ 63 ≠ 0 ∧ decoded.magnitude.significand.val ≠ 0) :=
  (decoded_success word field cell decoded called).2

end Navier.SourceProofs.Arithmetic.AffineFiniteGuard

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_some_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_some_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_none_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_none_eq

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_total

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_refused

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.decoded_success

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.finite_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.successful_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.successful_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.AffineFiniteGuard.normalized_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineFiniteGuard.normalized_sign
