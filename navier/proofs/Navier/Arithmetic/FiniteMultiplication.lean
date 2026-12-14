import Navier.Arithmetic.FiniteOperand
import Navier.Arithmetic.DecodedProduct
import Navier.Arithmetic.ProductRounding
import Navier.Semantics.FiniteMultiplication

/-! Finite operand admission and one source-backed binary64 multiplication. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding reference.operations
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.Encoding
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.FiniteOperand
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.ProductRounding
open Navier.Semantics.BinaryEncoding Navier.Semantics.FiniteMultiplication

namespace Navier.SourceProofs.Arithmetic.FiniteMultiplication

private theorem sign_spec (left right : Std.U64) :
    ∃ sign,
      (do
        let mixed ← lift (left ^^^ right)
        let high ← mixed >>> 63#i32
        if high != 0#u64 then ok Sign.Negative else ok Sign.Positive) = ok sign ∧
      negative sign = (negativeBit .binary64 left.val != negativeBit .binary64 right.val) := by
  obtain ⟨high, shifted, shifted_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec (left ^^^ right) 63#i32 (by decide) (by decide))
  have high_value : high.val = (left.val / 2 ^ 63) ^^^ (right.val / 2 ^ 63) := by
    simp only [UScalar.val_xor, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow] at shifted_value
    change high.val = (left.val / 2 ^ 63) ^^^ (right.val / 2 ^ 63) at shifted_value
    exact shifted_value
  have left_bit : left.val / 2 ^ 63 = 0 ∨ left.val / 2 ^ 63 = 1 := by
    have bound := left.hBounds
    change left.val < 2 ^ 64 at bound
    omega
  have right_bit : right.val / 2 ^ 63 = 0 ∨ right.val / 2 ^ 63 = 1 := by
    have bound := right.hBounds
    change right.val < 2 ^ 64 at bound
    omega
  simp only [lift, bind_tc_ok, shifted]
  rcases left_bit with l | l <;> rcases right_bit with r | r
  all_goals
    rw [l, r] at high_value
    norm_num only [Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at high_value
    simp only [negativeBit, Format.signBit, l, r]
    first
    | (have zero : high = 0#u64 := by scalar_tac
       exact ⟨.Positive, by simp [zero], rfl⟩)
    | (have one : high = 1#u64 := by scalar_tac
       exact ⟨.Negative, by simp [one], rfl⟩)

theorem multiply_spec (left right : FiniteBinary64) (left_valid : Valid left) (right_valid : Valid right) :
    ∃ word, FiniteBinary64.multiply left right = ok word ∧ Product left.bits.val right.bits.val word.val := by
  obtain ⟨sign, signed, sign_value⟩ := sign_spec left.bits right.bits
  obtain ⟨magnitude, multiplied, exact_product⟩ := spec_imp_exists
    (product_spec left.decoded.magnitude right.decoded.magnitude
      (decoded_valid _ _ left_valid) (decoded_valid _ _ right_valid))
  have magnitude_value : denote magnitude = Word.magnitude left.bits * Word.magnitude right.bits := by
    rw [exact_product, decoded_magnitude _ _ left_valid, decoded_magnitude _ _ right_valid]
  obtain ⟨encoded, rounded, _, result⟩ := round_product_units_spec .Binary64 sign magnitude
  obtain ⟨word, transported, word_value⟩ := word_to_bits_spec encoded
  refine ⟨word, ?_, left.bits.hBounds, right.bits.hBounds, Word.magnitude left.bits, Word.magnitude right.bits,
    decoded_word _ (by simpa only [unsigned_exponent] using left_valid.1.1.1),
    decoded_word _ (by simpa only [unsigned_exponent] using right_valid.1.1.1), ?_⟩
  · have composed := congrArg (fun input : Result Sign => do
      let sign ← input
      let magnitude ← reference.product.product left.decoded.magnitude right.decoded.magnitude
      let encoded ← BinaryFormat.round_product_units .Binary64 sign magnitude
      BinaryWord.to_bits encoded) signed
    simpa only [FiniteBinary64.multiply, bind_assoc, bind_tc_ok, binary64.Finite.impl.magnitude,
      multiplied, rounded, transported] using composed
  · simpa only [format, magnitude_value, sign_value, word_value] using result

theorem multiply_admitted (left right : Std.U64)
    (left_finite : Word.exponent left < 2047) (right_finite : Word.exponent right < 2047) :
    ∃ a b word, FiniteBinary64.from_bits left = ok (some a) ∧
      FiniteBinary64.from_bits right = ok (some b) ∧ FiniteBinary64.multiply a b = ok word ∧
      Product left.val right.val word.val := by
  obtain ⟨a, admitted_left, a_word, a_valid⟩ := admitted left left_finite
  obtain ⟨b, admitted_right, b_word, b_valid⟩ := admitted right right_finite
  obtain ⟨word, multiplied, product⟩ := multiply_spec a b a_valid b_valid
  exact ⟨a, b, word, admitted_left, admitted_right, multiplied, by simpa only [a_word, b_word] using product⟩

end Navier.SourceProofs.Arithmetic.FiniteMultiplication

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplication.multiply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplication.multiply_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteMultiplication.multiply_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteMultiplication.multiply_admitted
