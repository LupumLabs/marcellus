import Navier.Arithmetic.FiniteOperand
import Navier.Arithmetic.DecodedProduct
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Subtract
import Navier.Arithmetic.ProductRounding
import Navier.Semantics.FiniteAddition

/-! Exact signed combination followed by one source-backed binary64 rounding. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding reference.operations
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Encoding
open Navier.SourceProofs.Arithmetic.FiniteOperand
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.ProductRounding
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.FiniteAddition

namespace Navier.SourceProofs.Arithmetic.FiniteAddition

set_option exponentiation.threshold 8192

private theorem pair_fits (a b : Nat) (a_bound : a < 2 ^ 2098) (b_bound : b < 2 ^ 2098) :
    a * 2 ^ 1074 + b * 2 ^ 1074 < radix ^ 66 := by
  rw [← Nat.add_mul]
  calc
    _ < (2 ^ 2098 + 2 ^ 2098) * 2 ^ 1074 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ = 2 ^ 3173 := by rw [← two_mul, ← pow_succ', ← pow_add]
    _ < radix ^ 66 := by
      change 2 ^ 3173 < (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

private theorem round_result (negative : Bool) (magnitude : reference.Register 66#usize) :
    ∃ word,
      (do
        let sign ← if negative then ok Sign.Negative else ok Sign.Positive
        let encoded ← BinaryFormat.round_product_units .Binary64 sign magnitude
        BinaryWord.to_bits encoded) = ok word ∧ Rounded .binary64 negative (denote magnitude) word.val := by
  let sign := if negative then Sign.Negative else Sign.Positive
  obtain ⟨encoded, rounded, _, result⟩ := round_product_units_spec .Binary64 sign magnitude
  obtain ⟨word, transported, word_value⟩ := word_to_bits_spec encoded
  refine ⟨word, ?_, ?_⟩
  · have selected : (if negative then ok Sign.Negative else ok Sign.Positive) = ok sign := by
      cases negative <;> rfl
    rw [selected, bind_tc_ok, rounded, bind_tc_ok, transported]
  · have signed : Encoding.negative sign = negative := by cases negative <;> rfl
    simpa only [format, signed, word_value] using result

theorem add_signed_spec (left right : FiniteBinary64) (right_negative : Bool)
    (left_valid : Valid left) (right_valid : Valid right) :
    ∃ word, FiniteBinary64.add_signed left right right_negative = ok word ∧
      RoundedSum (negativeBit .binary64 left.bits.val) right_negative
        (Word.magnitude left.bits) (Word.magnitude right.bits) word.val := by
  obtain ⟨high, shifted, high_sign⟩ := sign_bit_spec left.bits
  obtain ⟨a, left_product, left_exact⟩ := spec_imp_exists
    (product_spec left.decoded.magnitude one (decoded_valid _ _ left_valid) one_valid)
  obtain ⟨b, right_product, right_exact⟩ := spec_imp_exists
    (product_spec right.decoded.magnitude one (decoded_valid _ _ right_valid) one_valid)
  have a_value : denote a = Word.magnitude left.bits * 2 ^ 1074 := by
    rw [left_exact, one_magnitude, decoded_magnitude _ _ left_valid]
  have b_value : denote b = Word.magnitude right.bits * 2 ^ 1074 := by
    rw [right_exact, one_magnitude, decoded_magnitude _ _ right_valid]
  let left_negative := negativeBit .binary64 left.bits.val
  let x := Word.magnitude left.bits
  let y := Word.magnitude right.bits
  have combined : ∃ negative magnitude,
      (if left_negative = right_negative then do
          let (_, result) ← reference.Register.overflowing_add a b
          ok (left_negative, result)
        else do
          let order ← reference.Register.compare a b
          match order with
          | .lt => do
            let result ← reference.Register.subtract b a
            ok (right_negative, result)
          | .eq => ok (false, reference.Register.ZERO 66#usize)
          | .gt => do
            let result ← reference.Register.subtract a b
            ok (left_negative, result)) = ok (negative, magnitude) ∧
      denote magnitude = (exactSum left_negative right_negative x y).natAbs * 2 ^ 1074 ∧
      negative = resultNegative left_negative right_negative (exactSum left_negative right_negative x y) := by
    by_cases same : left_negative = right_negative
    · have x_bound : x < 2 ^ 2098 := by
        change Word.magnitude left.bits < 2 ^ 2098
        rw [← decoded_magnitude _ _ left_valid]
        exact magnitude_bound _ (decoded_valid _ _ left_valid)
      have y_bound : y < 2 ^ 2098 := by
        change Word.magnitude right.bits < 2 ^ 2098
        rw [← decoded_magnitude _ _ right_valid]
        exact magnitude_bound _ (decoded_valid _ _ right_valid)
      obtain ⟨magnitude, added, value⟩ := overflowing_add_exact a b
        (by rw [a_value, b_value]; exact pair_fits x y x_bound y_bound)
      obtain ⟨absolute, sign⟩ := same_sign right_negative x y
      refine ⟨left_negative, magnitude, ?_, ?_, ?_⟩
      · simp only [if_pos same, added, bind_tc_ok]
        rfl
      · rw [same, absolute, value, a_value, b_value, Nat.add_mul]
      · simpa only [same] using sign.symm
    · obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec a b)
      change Ordered (denote a) (denote b) order at ordered
      rw [if_neg same, compared, bind_tc_ok]
      cases order with
      | lt =>
        have larger : x < y := (Nat.mul_lt_mul_right (Nat.two_pow_pos 1074)).mp
          (by simpa only [Ordered, a_value, b_value] using ordered)
        obtain ⟨magnitude, subtracted, value⟩ := spec_imp_exists (subtract_exact b a (Nat.le_of_lt ordered))
        obtain ⟨absolute, sign⟩ := right_larger left_negative right_negative same larger
        refine ⟨right_negative, magnitude, by simp [subtracted], ?_, sign.symm⟩
        rw [absolute, Nat.sub_mul]
        rw [a_value, b_value] at value
        omega
      | eq =>
        have equal : x = y := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 1074)
          (by simpa only [a_value, b_value, Ordered] using ordered)
        obtain ⟨zero, sign⟩ := cancellation left_negative right_negative same y
        have empty : denote (reference.Register.ZERO 66#usize) = 0 := by
          simpa [denote, reference.Register.ZERO] using
            Tolerance.value_repeat_zero (N := 66#usize) 66 (Nat.le_refl _)
        exact ⟨false, reference.Register.ZERO 66#usize, rfl,
          by rw [equal, zero, Int.natAbs_zero, zero_mul, empty], by rw [equal, zero]; exact sign.symm⟩
      | gt =>
        have larger : y < x := (Nat.mul_lt_mul_right (Nat.two_pow_pos 1074)).mp
          (by simpa only [Ordered, a_value, b_value] using ordered)
        obtain ⟨magnitude, subtracted, value⟩ := spec_imp_exists (subtract_exact a b (Nat.le_of_lt ordered))
        obtain ⟨absolute, sign⟩ := left_larger left_negative right_negative same larger
        refine ⟨left_negative, magnitude, by simp [subtracted], ?_, sign.symm⟩
        rw [absolute, Nat.sub_mul]
        rw [a_value, b_value] at value
        omega
  obtain ⟨negative, magnitude, combined, magnitude_value, sign_value⟩ := combined
  obtain ⟨word, rounded, result⟩ := round_result negative magnitude
  refine ⟨word, ?_, ?_⟩
  · dsimp only [left_negative] at combined
    unfold FiniteBinary64.add_signed
    simp only [shifted, bind_tc_ok, binary64.Finite.impl.magnitude, one_call, left_product, right_product,
      high_sign]
    have composed := congrArg (fun input : Result (Bool × reference.Register 66#usize) => do
      let (negative, magnitude) ← input
      let sign ← if negative then ok Sign.Negative else ok Sign.Positive
      let encoded ← BinaryFormat.round_product_units .Binary64 sign magnitude
      BinaryWord.to_bits encoded) combined
    cases negative <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok] at rounded composed ⊢
    all_goals
      rw [rounded] at composed
      convert composed using 1
      congr 1
      funext pair
      rcases pair with ⟨flag, register⟩
      cases flag <;> rfl
  · simpa only [RoundedSum, magnitude_value, sign_value, x, y, left_negative] using result

theorem add_spec (left right : FiniteBinary64) (left_valid : Valid left) (right_valid : Valid right) :
    ∃ word, FiniteBinary64.add left right = ok word ∧ Evaluates .add left.bits.val right.bits.val word.val := by
  obtain ⟨high, shifted, sign⟩ := sign_bit_spec right.bits
  obtain ⟨word, called, result⟩ := add_signed_spec left right (negativeBit .binary64 right.bits.val) left_valid right_valid
  refine ⟨word, ?_, left.bits.hBounds, right.bits.hBounds, Word.magnitude left.bits, Word.magnitude right.bits,
    decoded_word _ (by simpa only [unsigned_exponent] using left_valid.1.1.1),
    decoded_word _ (by simpa only [unsigned_exponent] using right_valid.1.1.1), result⟩
  simp only [FiniteBinary64.add, shifted, bind_tc_ok, sign, called]

theorem subtract_spec (left right : FiniteBinary64) (left_valid : Valid left) (right_valid : Valid right) :
    ∃ word, FiniteBinary64.subtract left right = ok word ∧ Evaluates .subtract left.bits.val right.bits.val word.val := by
  obtain ⟨high, shifted, sign⟩ := sign_bit_spec right.bits
  have flipped : decide (high = 0#u64) = !negativeBit .binary64 right.bits.val := by
    rw [← sign]
    by_cases zero : high = 0#u64 <;> simp [zero]
  obtain ⟨word, called, result⟩ := add_signed_spec left right (!negativeBit .binary64 right.bits.val) left_valid right_valid
  refine ⟨word, ?_, left.bits.hBounds, right.bits.hBounds, Word.magnitude left.bits, Word.magnitude right.bits,
    decoded_word _ (by simpa only [unsigned_exponent] using left_valid.1.1.1),
    decoded_word _ (by simpa only [unsigned_exponent] using right_valid.1.1.1), result⟩
  simp only [FiniteBinary64.subtract, shifted, bind_tc_ok, flipped, called]

theorem add_admitted (left right : Std.U64)
    (left_finite : Word.exponent left < 2047) (right_finite : Word.exponent right < 2047) :
    ∃ a b word, FiniteBinary64.from_bits left = ok (some a) ∧
      FiniteBinary64.from_bits right = ok (some b) ∧ FiniteBinary64.add a b = ok word ∧
      Evaluates .add left.val right.val word.val := by
  obtain ⟨a, admitted_left, a_word, a_valid⟩ := admitted left left_finite
  obtain ⟨b, admitted_right, b_word, b_valid⟩ := admitted right right_finite
  obtain ⟨word, added, result⟩ := add_spec a b a_valid b_valid
  exact ⟨a, b, word, admitted_left, admitted_right, added, by simpa only [a_word, b_word] using result⟩

theorem subtract_admitted (left right : Std.U64)
    (left_finite : Word.exponent left < 2047) (right_finite : Word.exponent right < 2047) :
    ∃ a b word, FiniteBinary64.from_bits left = ok (some a) ∧
      FiniteBinary64.from_bits right = ok (some b) ∧ FiniteBinary64.subtract a b = ok word ∧
      Evaluates .subtract left.val right.val word.val := by
  obtain ⟨a, admitted_left, a_word, a_valid⟩ := admitted left left_finite
  obtain ⟨b, admitted_right, b_word, b_valid⟩ := admitted right right_finite
  obtain ⟨word, subtracted, result⟩ := subtract_spec a b a_valid b_valid
  exact ⟨a, b, word, admitted_left, admitted_right, subtracted, by simpa only [a_word, b_word] using result⟩

end Navier.SourceProofs.Arithmetic.FiniteAddition

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAddition.add_signed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAddition.add_signed_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAddition.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAddition.add_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAddition.subtract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAddition.subtract_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAddition.add_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAddition.add_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteAddition.subtract_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteAddition.subtract_admitted
