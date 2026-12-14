import Navier.IntegerConstructionSource.Funs
import Navier.Barrier.IntegerAdmission
import Mathlib.Data.Rat.Cast.CharZero

/-! Native i64 construction establishes the storage premises required by admission. -/

open Aeneas Aeneas.Std Result WP NavierIntegerConstructionSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Barrier.IntegerBits

namespace Navier.SourceProofs.Barrier.IntegerConstruction

private theorem inline_magnitude (word : Std.U64) :
    magnitude ⟨.Inline (some word)⟩ = word.val := by
  simp [magnitude, words, value_succ, value_zero]

private theorem empty_magnitude : magnitude ⟨.Inline none⟩ = 0 := by
  simp [magnitude, words, value_zero]

theorem unsigned_from_word (word : Std.U64) :
    ∃ result, num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from word = ok result ∧
      Normalized result ∧ Reportable result ∧ magnitude result = word.val := by
  by_cases zero : word = 0#u64
  · subst word
    refine ⟨⟨.Inline none⟩, ?_, ?_, ?_, empty_magnitude⟩
    · simp [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
        num_bigint.big_digit.BigDigits.from_digit, num_bigint.big_digit.BigDigits.ZERO]
    · simp [Normalized, words]
    · simp [Reportable, words]
  · refine ⟨⟨.Inline (some word)⟩, ?_, ?_, ?_, inline_magnitude word⟩
    · simp [num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
        num_bigint.big_digit.BigDigits.from_digit, zero]
    · have nonzero : word.val ≠ 0 := by scalar_tac
      simpa [Normalized, words] using nonzero
    · simp [Reportable, words]

private theorem zero_valid : Valid num_bigint.bigint.BigInt.ZERO ∧
    Reportable num_bigint.bigint.BigInt.ZERO.data ∧ integer num_bigint.bigint.BigInt.ZERO = 0 := by
  simp [num_bigint.bigint.BigInt.ZERO, num_bigint.biguint.BigUint.ZERO,
    num_bigint.big_digit.BigDigits.ZERO, Valid, Normalized, Reportable, words,
    magnitude, value_zero, integer]

theorem from_unsigned_spec (word : Std.U64) :
    ∃ result, num_bigint.bigint.BigInt.Insts.CoreConvertFromU64.from word = ok result ∧
      Valid result ∧ Reportable result.data ∧ integer result = (word.val : ℤ) := by
  by_cases positive : word > 0#u64
  · obtain ⟨data, called, normalized, bounded, meaning⟩ := unsigned_from_word word
    refine ⟨⟨.Plus, data⟩, ?_, ?_, bounded, ?_⟩
    · simp [num_bigint.bigint.BigInt.Insts.CoreConvertFromU64.from, positive, called]
    · refine ⟨normalized, ?_⟩
      have nonzero : word.val ≠ 0 := by scalar_tac
      simp [meaning, nonzero]
    · simp [integer, meaning]
  · have zero : word.val = 0 := by scalar_tac
    exact ⟨num_bigint.bigint.BigInt.ZERO,
      by simp [num_bigint.bigint.BigInt.Insts.CoreConvertFromU64.from, positive],
      zero_valid.1, zero_valid.2.1, by simpa [zero] using zero_valid.2.2⟩

theorem from_signed_spec (word : Std.I64) :
    ∃ result, num_bigint.bigint.BigInt.Insts.CoreConvertFromI64.from word = ok result ∧
      Valid result ∧ Reportable result.data ∧ integer result = word.val := by
  have bounds := word.hBounds
  norm_num [IScalarTy.numBits] at bounds
  have max_value : core.num.U64.MAX.val = 2^64 - 1 := by rfl
  let cast := IScalar.hcast .U64 word
  by_cases nonnegative : word ≥ 0#i64
  · have cast_value : (cast.val : ℤ) = word.val := by
      dsimp [cast]
      rw [IScalar.hcast_val_eq]
      simp only [UScalarTy.numBits]
      have positive : 0 ≤ word.val := by scalar_tac
      omega
    obtain ⟨result, called, valid, bounded, meaning⟩ := from_unsigned_spec cast
    refine ⟨result, ?_, valid, bounded, meaning.trans cast_value⟩
    simpa [num_bigint.bigint.BigInt.Insts.CoreConvertFromI64.from, nonnegative, cast, lift]
      using called
  · have negative : word.val < 0 := by scalar_tac
    have cast_value : (cast.val : ℤ) = word.val + 2^64 := by
      dsimp [cast]
      rw [IScalar.hcast_val_eq]
      simp only [UScalarTy.numBits]
      omega
    obtain ⟨complement, subtracted, complement_value⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := core.num.U64.MAX) (y := cast) (by scalar_tac))
    obtain ⟨absolute, added, absolute_value⟩ := spec_imp_exists
      (Std.U64.add_spec (x := complement) (y := 1#u64) (by scalar_tac))
    have absolute_meaning : (absolute.val : ℤ) = -word.val := by scalar_tac
    obtain ⟨data, called, normalized, bounded, meaning⟩ := unsigned_from_word absolute
    refine ⟨⟨.Minus, data⟩, ?_, ?_, bounded, ?_⟩
    · simp [num_bigint.bigint.BigInt.Insts.CoreConvertFromI64.from, nonnegative,
        lift, show IScalar.hcast .U64 word = cast from rfl, subtracted, added, called]
    · refine ⟨normalized, ?_⟩
      have nonzero : absolute.val ≠ 0 := by omega
      simp [meaning, nonzero]
    · simp only [integer, meaning]
      omega

theorem one_spec :
    num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.one =
      ok num_bigint.bigint.BigInt.ONE ∧ Valid num_bigint.bigint.BigInt.ONE ∧
      Reportable num_bigint.bigint.BigInt.ONE.data ∧ integer num_bigint.bigint.BigInt.ONE = 1 := by
  simp [num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.one,
    num_bigint.bigint.BigInt.ONE, num_bigint.biguint.BigUint.ONE,
    num_bigint.big_digit.BigDigits.ONE, Valid, Normalized, Reportable, words,
    magnitude, value_succ, value_zero, integer]

theorem signed_width (word : Std.I64) : word.val.natAbs.size ≤ 64 := by
  rw [Nat.size_le]
  have bounds := word.hBounds
  norm_num [IScalarTy.numBits] at bounds
  have absolute := Int.natCast_natAbs word.val
  omega

variable [LibraryTypes] [Operations]

theorem integer_spec (word : Std.I64) :
    ∃ result, barrier.arithmetic.integer word = ok result ∧
      Valid result.numer ∧ Reportable result.numer.data ∧ integer result.numer = word.val ∧
      result.denom = num_bigint.bigint.BigInt.ONE := by
  obtain ⟨numerator, called, valid, bounded, meaning⟩ := from_signed_spec word
  refine ⟨⟨numerator, num_bigint.bigint.BigInt.ONE⟩, ?_, valid, bounded, meaning, rfl⟩
  simp [barrier.arithmetic.integer, called, num_rational.Ratio.from_integer,
    num_rational.Ratio.new_raw, num_bigint.bigint.BigInt.Insts.Num_traitsIdentitiesOne.one]

/-- Native construction needs no caller-supplied storage or denominator evidence. -/
theorem integer_admitted (word : Std.I64) :
    ∃ result, barrier.arithmetic.integer word = ok result ∧
      NavierBigIntSource.barrier.arithmetic.Arithmetic.admit result = ok (.Ok result) ∧
      integer result.denom = 1 ∧
      (integer result.numer : ℚ) / (integer result.denom : ℚ) = (word.val : ℚ) := by
  obtain ⟨result, called, valid, bounded, meaning, denominator⟩ := integer_spec word
  have denominator_valid : Valid result.denom ∧ Reportable result.denom.data := by
    rw [denominator]
    exact ⟨one_spec.2.1, one_spec.2.2.1⟩
  have denominator_value : integer result.denom = 1 := by
    rw [denominator]
    exact one_spec.2.2.2
  have within : IntegerAdmission.Within result := by
    constructor
    · rw [meaning]
      exact (signed_width word).trans (by decide)
    · simp [denominator_value]
  refine ⟨result, called, ?_, denominator_value, ?_⟩
  · rw [IntegerAdmission.admit_spec result valid bounded (fun _ => denominator_valid)]
    simp [within]
  · simp [meaning, denominator_value]

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.unsigned_from_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unsigned_from_word

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.from_unsigned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_unsigned_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.from_signed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_signed_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.signed_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_width

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.integer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerConstruction.integer_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_admitted

end Navier.SourceProofs.Barrier.IntegerConstruction
