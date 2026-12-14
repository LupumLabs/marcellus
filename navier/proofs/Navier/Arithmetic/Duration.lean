import Navier.Arithmetic.FiniteDecoding

/-! Duration admission retains the word and excludes negative and nonfinite time. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.duration
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.Arithmetic.Duration

def Valid (duration : reference.duration.Duration) : Prop :=
  Word.Decoded duration.bits duration.decoded

theorem from_bits_spec (word : Std.U64) :
    reference.duration.Duration.from_bits word ⦃ returned =>
      match returned with
      | .Ok duration => duration.bits = word ∧ Valid duration
      | .Err .Nonfinite => Word.exponent word = 2047
      | .Err .Negative => Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
          (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0) ⦄ := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at called
  unfold reference.duration.Duration.from_bits
  rw [called, bind_tc_ok]
  cases result with
  | Ok value => exact ⟨rfl, classified⟩
  | Err error => cases error <;> exact classified

theorem admitted (word : Std.U64) (domain : Word.Admitted word) :
    ∃ duration, reference.duration.Duration.from_bits word = ok (.Ok duration) ∧
      duration.bits = word ∧ Valid duration := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (from_bits_spec word)
  cases result with
  | Ok duration => exact ⟨duration, called, classified⟩
  | Err error =>
    cases error with
    | Nonfinite => have := domain.1; omega
    | Negative =>
      rcases domain.2 with sign | ⟨exponent, fraction⟩
      · exact False.elim (classified.2.1 sign)
      · rcases classified.2.2 with h | h <;> contradiction

theorem accessors (duration : reference.duration.Duration) :
    reference.duration.Duration.to_bits duration = ok duration.bits ∧
      reference.duration.Duration.parts duration = ok (duration.decoded.significand, duration.decoded.shift) :=
  ⟨rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.Duration

/-- info: 'Navier.SourceProofs.Arithmetic.Duration.Valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Duration.Valid

/-- info: 'Navier.SourceProofs.Arithmetic.Duration.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Duration.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Duration.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Duration.admitted

/-- info: 'Navier.SourceProofs.Arithmetic.Duration.accessors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Duration.accessors
