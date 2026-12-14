import Navier.Arithmetic.Duration

/-! Admission retains both duration words and orders their sign-cleared values. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.Arithmetic.ReleaseTimeWindow

def Valid (window : reference.history.release_time.ReleaseTimeWindow) : Prop :=
  Duration.Valid window.lower ∧ Duration.Valid window.upper ∧
    (unsigned window.lower.bits).val ≤ (unsigned window.upper.bits).val

def DurationRefusal (word : Std.U64) : reference.duration.DurationError → Prop
  | .Nonfinite => Word.exponent word = 2047
  | .Negative => Word.exponent word < 2047 ∧ word.val / 2 ^ 63 ≠ 0 ∧
      (Word.exponent word ≠ 0 ∨ Word.fraction word ≠ 0)

def Refusal (lower upper : Std.U64) :
    reference.history.release_time.ReleaseTimeWindowError → Prop
  | .Lower error => DurationRefusal lower error
  | .Upper error => Word.Admitted lower ∧ DurationRefusal upper error
  | .Reversed => Word.Admitted lower ∧ Word.Admitted upper ∧
      (unsigned upper).val < (unsigned lower).val

theorem from_bits_spec (lower upper : Std.U64) :
    reference.history.release_time.ReleaseTimeWindow.from_bits lower upper ⦃ returned =>
      match returned with
      | .Ok window => window.lower.bits = lower ∧ window.upper.bits = upper ∧ Valid window
      | .Err error => Refusal lower upper error ⦄ := by
  obtain ⟨left, left_call, left_spec⟩ := spec_imp_exists (Duration.from_bits_spec lower)
  unfold reference.history.release_time.ReleaseTimeWindow.from_bits
  rw [left_call, bind_tc_ok]
  cases left with
  | Err error => cases error <;> exact left_spec
  | Ok left =>
    simp only []
    obtain ⟨right, right_call, right_spec⟩ := spec_imp_exists (Duration.from_bits_spec upper)
    rw [right_call, bind_tc_ok]
    cases right with
    | Err error =>
      have admitted : Word.Admitted lower := left_spec.1 ▸ left_spec.2.1
      cases error <;> exact ⟨admitted, right_spec⟩
    | Ok right =>
      simp! only [lift, bind_tc_ok]
      change (if unsigned lower > unsigned upper then _ else _) ⦃ _ ⦄
      by_cases reversed : unsigned lower > unsigned upper
      · rw [if_pos reversed]
        exact ⟨left_spec.1 ▸ left_spec.2.1, right_spec.1 ▸ right_spec.2.1,
          (UScalar.lt_equiv _ _).mp reversed⟩
      · rw [if_neg reversed]
        refine ⟨left_spec.1, right_spec.1, left_spec.2, right_spec.2, ?_⟩
        rw [left_spec.1, right_spec.1]
        exact Nat.le_of_not_gt (fun h => reversed ((UScalar.lt_equiv _ _).mpr h))

theorem admitted (lower upper : Std.U64) (left : Word.Admitted lower)
    (right : Word.Admitted upper) (ordered : (unsigned lower).val ≤ (unsigned upper).val) :
    ∃ window, reference.history.release_time.ReleaseTimeWindow.from_bits lower upper = ok (.Ok window) ∧
      window.lower.bits = lower ∧ window.upper.bits = upper ∧ Valid window := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (from_bits_spec lower upper)
  cases returned with
  | Ok window => exact ⟨window, called, sound⟩
  | Err error =>
    cases error with
    | Lower error =>
      cases error with
      | Nonfinite => have := left.1; change Word.exponent lower = 2047 at sound; omega
      | Negative =>
        change Word.exponent lower < 2047 ∧ _ ∧ _ at sound
        rcases left.2 with sign | ⟨exponent, fraction⟩
        · exact False.elim (sound.2.1 sign)
        · rcases sound.2.2 with h | h <;> contradiction
    | Upper error =>
      cases error with
      | Nonfinite => have := right.1; change _ ∧ Word.exponent upper = 2047 at sound; omega
      | Negative =>
        change _ ∧ Word.exponent upper < 2047 ∧ _ ∧ _ at sound
        rcases right.2 with sign | ⟨exponent, fraction⟩
        · exact False.elim (sound.2.2.1 sign)
        · rcases sound.2.2.2 with h | h <;> contradiction
    | Reversed => change _ ∧ _ ∧ (unsigned upper).val < (unsigned lower).val at sound; omega

theorem accessors (window : reference.history.release_time.ReleaseTimeWindow) :
    reference.history.release_time.ReleaseTimeWindow.impl.lower window = ok window.lower ∧
      reference.history.release_time.ReleaseTimeWindow.impl.upper window = ok window.upper := ⟨rfl, rfl⟩

theorem magnitude_order (lower upper : Std.U64) (left : Word.Admitted lower)
    (right : Word.Admitted upper) (ordered : (unsigned lower).val ≤ (unsigned upper).val) :
    Word.magnitude lower ≤ Word.magnitude upper := by
  rcases Nat.lt_or_eq_of_le ordered with strict | same
  · have decoded_lower := decoded_word lower left.1
    have decoded_upper := decoded_word upper right.1
    rw [← unsigned_value] at decoded_lower decoded_upper
    exact (Navier.Semantics.BinaryEncoding.decode_strict_mono decoded_lower decoded_upper strict).le
  · have same_word : unsigned lower = unsigned upper := UScalar.eq_of_val_eq same
    have same_magnitude := congrArg Word.magnitude same_word
    simpa only [unsigned_magnitude] using same_magnitude.le

theorem physical_order (window : reference.history.release_time.ReleaseTimeWindow) (valid : Valid window) :
    Word.magnitude window.lower.bits ≤ Word.magnitude window.upper.bits :=
  magnitude_order _ _ valid.1.1 valid.2.1.1 valid.2.2

theorem signed_zero_words_retained :
    ∃ window, reference.history.release_time.ReleaseTimeWindow.from_bits
        9223372036854775808#u64 0#u64 = ok (.Ok window) ∧
      window.lower.bits = 9223372036854775808#u64 ∧ window.upper.bits = 0#u64 ∧ Valid window := by
  apply admitted <;> norm_num [Word.Admitted, Word.exponent, Word.fraction, unsigned_value]

end Navier.SourceProofs.Arithmetic.ReleaseTimeWindow

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.admitted

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.accessors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.accessors

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.physical_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.physical_order

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.magnitude_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.magnitude_order

/-- info: 'Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.signed_zero_words_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ReleaseTimeWindow.signed_zero_words_retained
