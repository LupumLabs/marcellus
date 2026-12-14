import Navier.Arithmetic.FiniteDecoding

/-! Validated finite operands retain their original bits, including signed zero. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.Semantics.BinaryEncoding

namespace Navier.SourceProofs.Arithmetic.FiniteOperand

def Valid (operand : FiniteBinary64) : Prop := FiniteDecoded operand.bits operand.decoded

theorem from_bits_spec (word : Std.U64) :
    FiniteBinary64.from_bits word ⦃ returned =>
      match returned with
      | some operand => operand.bits = word ∧ Valid operand
      | none => Word.exponent word = 2047 ⦄ := by
  obtain ⟨decoded, called, classified⟩ := spec_imp_exists (finite_from_bits_spec word)
  unfold FiniteBinary64.from_bits
  rw [called, bind_tc_ok]
  cases decoded <;> simp only [spec_ok, Valid]
  · exact classified
  · exact ⟨trivial, classified⟩

theorem admitted (word : Std.U64) (finite : Word.exponent word < 2047) :
    ∃ operand, FiniteBinary64.from_bits word = ok (some operand) ∧ operand.bits = word ∧ Valid operand := by
  obtain ⟨operand, called, classified⟩ := spec_imp_exists (from_bits_spec word)
  cases operand with
  | none => omega
  | some operand => exact ⟨operand, called, classified⟩

theorem refused (word : Std.U64) (nonfinite : Word.exponent word = 2047) :
    FiniteBinary64.from_bits word = ok none := by
  simp only [FiniteBinary64.from_bits, finite_nonfinite word nonfinite, bind_tc_ok]

theorem to_bits_spec (operand : FiniteBinary64) : FiniteBinary64.to_bits operand = ok operand.bits := rfl

theorem admitted_round_trip (word : Std.U64) (operand : FiniteBinary64)
    (actual : FiniteBinary64.from_bits word = ok (some operand)) :
    FiniteBinary64.to_bits operand = ok word ∧ Valid operand := by
  have classified := from_bits_spec word
  simp only [actual, spec_ok] at classified
  exact ⟨by rw [to_bits_spec, classified.1], classified.2⟩

theorem sign_bit_spec (word : Std.U64) :
    ∃ high, word >>> 63#i32 = ok high ∧ (high != 0#u64) = negativeBit .binary64 word.val := by
  obtain ⟨high, shifted, high_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have value : high.val = word.val / 2 ^ 63 := by
    simp only [Nat.shiftRight_eq_div_pow] at high_value
    exact high_value
  refine ⟨high, shifted, ?_⟩
  by_cases zero : high = 0#u64
  · have sign_zero : word.val / 2 ^ 63 = 0 := by scalar_tac
    simp only [zero, bne_self_eq_false, negativeBit, Format.signBit, sign_zero, ne_eq,
      not_true_eq_false, decide_false]
  · have sign_nonzero : word.val / 2 ^ 63 ≠ 0 := by scalar_tac
    have flag : (high != 0#u64) = true := by simp [zero]
    rw [flag]
    change true = decide (word.val / 2 ^ 63 ≠ 0)
    exact (decide_eq_true sign_nonzero).symm

end Navier.SourceProofs.Arithmetic.FiniteOperand

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.Valid

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.admitted

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.refused

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.to_bits_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.to_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.admitted_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.admitted_round_trip

/-- info: 'Navier.SourceProofs.Arithmetic.FiniteOperand.sign_bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FiniteOperand.sign_bit_spec
