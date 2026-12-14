import Navier.ArithmeticSource.Funs
import Navier.Word
import Navier.Semantics.BinaryEncoding

/-! Shared finite stored-word decoding, with real-valued zero normalization. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource

namespace Navier.SourceProofs.Arithmetic.FiniteDecoding

theorem decoder_shared (word : Std.U64) :
    binary64.Nonnegative.from_bits word = NavierSource.binary64.Nonnegative.from_bits word := rfl

theorem parts_shared (word : binary64.Nonnegative) :
    binary64.Nonnegative.parts word = NavierSource.binary64.Nonnegative.parts word := rfl

theorem decoded_return (word : Std.U64) (decoded : binary64.Nonnegative)
    (actual : binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    Word.Decoded word decoded := by
  rw [decoder_shared] at actual
  exact Word.from_bits_value word decoded actual

def unsigned (word : Std.U64) : Std.U64 := word &&& 9223372036854775807#u64

theorem unsigned_value (word : Std.U64) : (unsigned word).val = word.val % 2 ^ 63 := by
  simp only [unsigned, UScalar.val_and]
  change word.val &&& (2 ^ 63 - 1) = word.val % 2 ^ 63
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem unsigned_exponent (word : Std.U64) : Word.exponent (unsigned word) = Word.exponent word := by
  unfold Word.exponent
  rw [unsigned_value]
  have split : (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 := by rw [← pow_add]
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem unsigned_fraction (word : Std.U64) : Word.fraction (unsigned word) = Word.fraction word := by
  unfold Word.fraction
  rw [unsigned_value]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 52 ≤ 63))

theorem unsigned_sign (word : Std.U64) : (unsigned word).val / 2 ^ 63 = 0 := by
  rw [unsigned_value]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))

theorem unsigned_magnitude (word : Std.U64) : Word.magnitude (unsigned word) = Word.magnitude word := by
  simp only [Word.magnitude, unsigned_exponent, unsigned_fraction]

def FiniteDecoded (word : Std.U64) (decoded : binary64.Finite) : Prop :=
  Word.Decoded (unsigned word) decoded.magnitude ∧
    decoded.negative = decide (word.val / 2 ^ 63 ≠ 0 ∧ decoded.magnitude.significand.val ≠ 0)

theorem finite_from_bits_spec (word : Std.U64) :
    binary64.Finite.from_bits word ⦃ returned =>
      match returned with
      | some decoded => FiniteDecoded word decoded
      | none => Word.exponent word = 2047 ⦄ := by
  have high : (1#u64 <<< 63#i32 : Result Std.U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : Std.U64) = 9223372036854775807#u64 := rfl
  obtain ⟨result, called, arithmetic⟩ := spec_imp_exists (Word.from_bits_spec (unsigned word))
  rw [← decoder_shared] at called
  unfold binary64.Finite.from_bits
  simp! only [high, lift, bind_tc_ok, mask]
  change (do
    let result ← binary64.Nonnegative.from_bits (unsigned word)
    match result with
    | .Ok magnitude => do
      let sign ← word >>> 63#i32
      if sign != 0#u64 then do
        let (significand, _) ← binary64.Nonnegative.parts magnitude
        ok (some (binary64.Finite.mk magnitude (significand != 0#u64)))
      else ok (some (binary64.Finite.mk magnitude false))
    | .Err _ => ok none) ⦃ _ ⦄
  rw [called, bind_tc_ok]
  cases result with
  | Err error =>
    cases error with
    | Nonfinite => simpa only [spec_ok, unsigned_exponent] using arithmetic
    | Negative => exact False.elim (arithmetic.2.1 (unsigned_sign word))
  | Ok magnitude =>
    obtain ⟨sign, shifted, sign_value, _⟩ := spec_imp_exists
      (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
    have sign_div : sign.val = word.val / 2 ^ 63 := by
      simp only [Nat.shiftRight_eq_div_pow] at sign_value
      exact sign_value
    simp! only [shifted, bind_tc_ok]
    by_cases zero : sign = 0#u64
    · have sign_zero : word.val / 2 ^ 63 = 0 := by scalar_tac
      simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok, FiniteDecoded]
      exact ⟨arithmetic, by simp only [sign_zero, ne_eq, not_true_eq_false, false_and, decide_false]⟩
    · have flag : (sign != 0#u64) = true := by simp [zero]
      have sign_nonzero : word.val / 2 ^ 63 ≠ 0 := by scalar_tac
      simp! only [flag, ↓reduceIte, binary64.Nonnegative.parts, bind_tc_ok, spec_ok, FiniteDecoded]
      refine ⟨arithmetic, ?_⟩
      by_cases nonzero : magnitude.significand = 0#u64
      · simp only [nonzero, bne_self_eq_false]
        exact (decide_eq_false (fun h => h.2 rfl)).symm
      · have value_nonzero : magnitude.significand.val ≠ 0 := by scalar_tac
        have nonzero_flag : (magnitude.significand != 0#u64) = true := by simp [nonzero]
        rw [nonzero_flag]
        exact (decide_eq_true ⟨sign_nonzero, value_nonzero⟩).symm

theorem finite_decoded_return (word : Std.U64) (decoded : binary64.Finite)
    (actual : binary64.Finite.from_bits word = ok (some decoded)) : FiniteDecoded word decoded := by
  have specification := finite_from_bits_spec word
  simpa only [actual, spec_ok] using specification

theorem finite_nonfinite (word : Std.U64) (nonfinite : Word.exponent word = 2047) :
    binary64.Finite.from_bits word = ok none := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result with
  | none => exact called
  | some value =>
    have bound := specification.1.1.1
    rw [unsigned_exponent, nonfinite] at bound
    omega

theorem decoded_word (word : Std.U64) (finite : Word.exponent word < 2047) :
    Navier.Semantics.BinaryEncoding.decode .binary64 (word.val % 2 ^ 63) = some (Word.magnitude word) := by
  have exponent : (word.val % 2 ^ 63) / 2 ^ 52 = Word.exponent word := by
    unfold Word.exponent
    have split : (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 := by rw [← pow_add]
    rw [split, Nat.mod_mul_right_div_self]
  have fraction : (word.val % 2 ^ 63) % 2 ^ 52 = Word.fraction word :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 52 ≤ 63))
  have bounded : word.val % 2 ^ 63 < Navier.Semantics.BinaryEncoding.Format.infinity .binary64 := by
    change word.val % 2 ^ 63 < 2047 * 2 ^ 52
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp (exponent ▸ finite)
  unfold Navier.Semantics.BinaryEncoding.decode
  rw [if_pos bounded]
  change some (if (word.val % 2 ^ 63) / 2 ^ 52 = 0 then (word.val % 2 ^ 63) % 2 ^ 52
    else (2 ^ 52 + (word.val % 2 ^ 63) % 2 ^ 52) * 2 ^ ((word.val % 2 ^ 63) / 2 ^ 52 - 1)) = _
  rw [exponent, fraction]
  rfl

end Navier.SourceProofs.Arithmetic.FiniteDecoding

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.decoder_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.decoder_shared

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.parts_shared' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.parts_shared

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.decoded_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.decoded_return
/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_value

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_exponent

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_fraction

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_sign

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.unsigned_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.FiniteDecoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.FiniteDecoded

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_decoded_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_decoded_return

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.finite_nonfinite


/-- info: 'Navier.SourceProofs.Arithmetic.FiniteDecoding.decoded_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteDecoding.decoded_word
