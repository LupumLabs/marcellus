import Navier.BigIntSource.Funs
import Navier.Inventory
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log

/-! Native magnitude reports for normalized, length-bounded limb storage. -/

open Aeneas Aeneas.Std Result WP NavierBigIntSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Barrier.IntegerBits

abbrev Digits := num_bigint.big_digit.BigDigits
abbrev Unsigned := num_bigint.biguint.BigUint
abbrev Signed := num_bigint.bigint.BigInt

def words : Digits → List Std.U64
  | .Inline none => []
  | .Inline (some word) => [word]
  | .Heap values => values.val

def magnitude (a : Unsigned) : ℕ := value (words a.data) (words a.data).length

def Normalized (a : Unsigned) : Prop :=
  ∀ word, (words a.data).getLast? = some word → word.val ≠ 0

/-- The multiplication in native bits must fit before leading zeros are removed. -/
def Reportable (a : Unsigned) : Prop := (words a.data).length * 64 < 2^64

theorem last_spec (digits : Digits) :
    num_bigint.big_digit.BigDigits.last digits = ok (words digits).getLast? := by
  cases digits with
  | Inline value => cases value <;> rfl
  | Heap values => rfl

theorem len_spec (digits : Digits) :
    ∃ length, num_bigint.big_digit.BigDigits.len digits = ok length ∧
      length.val = (words digits).length := by
  cases digits with
  | Inline value => cases value <;> exact ⟨_, rfl, rfl⟩
  | Heap values => exact ⟨_, rfl, rfl⟩

private theorem word_top (word : Std.U64) (positive : 0 < word.val) :
    (core.num.U64.leading_zeros word).val = 63 - Nat.log 2 word.val ∧
      Nat.log 2 word.val < 64 ∧ 2 ^ Nat.log 2 word.val ≤ word.val ∧
      word.val < 2 ^ (Nat.log 2 word.val + 1) := by
  have nonzero : word.bv ≠ 0 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    change word.val = 0 at equal
    omega
  have bound : Nat.log 2 word.val < 64 := Nat.log_lt_of_lt_pow (by omega) word.hBounds
  refine ⟨?_, bound, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
  change (BitVec.ofNat 32 (BitVec.leadingZeros word.bv)).toNat = _
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.leadingZeros, if_neg nonzero]
  change (64 - Nat.log 2 word.val - 1) % 2^32 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem magnitude_top (a : Unsigned) (lower_words : List Std.U64) (word : Std.U64)
    (shape : words a.data = lower_words ++ [word]) (positive : 0 < word.val) :
    (magnitude a).size = 64 * lower_words.length + Nat.log 2 word.val + 1 := by
  obtain ⟨_, _, lower, upper⟩ := word_top word positive
  have digit : (lower_words ++ [word])[lower_words.length]!.val = word.val := by simp
  have bound := value_bound (lower_words ++ [word]) lower_words.length
  have lower_scaled := Nat.mul_le_mul_right (radix ^ lower_words.length) lower
  have upper_scaled := Nat.mul_le_mul_right (radix ^ lower_words.length)
    (show word.val + 1 ≤ 2 ^ (Nat.log 2 word.val + 1) by omega)
  have low : 2 ^ (64 * lower_words.length + Nat.log 2 word.val) ≤ magnitude a := by
    simp only [magnitude, shape, List.length_append, List.length_singleton, value_succ, digit]
    rw [pow_add, pow_mul]
    change radix ^ lower_words.length * 2 ^ Nat.log 2 word.val ≤ _
    nlinarith
  have high : magnitude a < 2 ^ (64 * lower_words.length + Nat.log 2 word.val + 1) := by
    simp only [magnitude, shape, List.length_append, List.length_singleton, value_succ, digit]
    rw [Nat.add_assoc, pow_add, pow_mul]
    change _ < radix ^ lower_words.length * 2 ^ (Nat.log 2 word.val + 1)
    nlinarith
  have l := Nat.lt_size.mpr low
  have h := Nat.size_le.mpr high
  omega

private theorem bits_eq (a : Unsigned) : num_bigint.biguint.BigUint.bits a = (do
    let last ← num_bigint.big_digit.BigDigits.last a.data
    match last with
    | none => ok 0#u64
    | some word =>
      let length ← num_bigint.big_digit.BigDigits.len a.data
      let total ← UScalar.cast .U64 length * 64#u64
      total - UScalar.cast .U64 (core.num.U64.leading_zeros word)) := by
  unfold num_bigint.biguint.BigUint.bits num_bigint.big_digit.BITS
  rfl

theorem unsigned_bits_spec (a : Unsigned) (normalized : Normalized a) (bounded : Reportable a) :
    ∃ count, num_bigint.biguint.BigUint.bits a = ok count ∧ count.val = (magnitude a).size := by
  rw [bits_eq, last_spec]
  cases last : (words a.data).getLast? with
  | none =>
    have empty : words a.data = [] := List.getLast?_eq_none_iff.mp last
    exact ⟨0#u64, by simp, by simp [magnitude, empty, value_zero]⟩
  | some word =>
    obtain ⟨lower_words, shape⟩ := List.getLast?_eq_some_iff.mp last
    have positive : 0 < word.val := Nat.pos_of_ne_zero (normalized word last)
    obtain ⟨zeros, log_bound, _, _⟩ := word_top word positive
    obtain ⟨length, length_call, length_value⟩ := len_spec a.data
    have length_shape : length.val = lower_words.length + 1 := by simp [length_value, shape]
    have length_bound : length.val * 64 < 2^64 := by simpa [Reportable, length_value] using bounded
    have cast_length : (UScalar.cast .U64 length).val = length.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using (show length.val < 2^64 by omega))
    have cast_zeros : (UScalar.cast .U64 (core.num.U64.leading_zeros word)).val =
        (core.num.U64.leading_zeros word).val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    obtain ⟨total, multiplied, total_value⟩ := spec_imp_exists
      (Std.U64.mul_spec (x := UScalar.cast .U64 length) (y := 64#u64) (by scalar_tac))
    obtain ⟨count, subtracted, count_value⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := total) (y := UScalar.cast .U64 (core.num.U64.leading_zeros word))
        (by scalar_tac))
    refine ⟨count, ?_, ?_⟩
    · simp only [bind_tc_ok, length_call, multiplied, subtracted]
    · rw [magnitude_top a lower_words word shape positive]
      scalar_tac

def integer (a : Signed) : ℤ :=
  match a.sign with
  | .Minus => -(magnitude a.data : ℤ)
  | .NoSign => 0
  | .Plus => magnitude a.data

/-- Native sign and magnitude agree, and the last stored limb is nonzero. -/
def Valid (a : Signed) : Prop :=
  Normalized a.data ∧ (a.sign = .NoSign ↔ magnitude a.data = 0)

theorem integer_magnitude (a : Signed) (valid : Valid a) :
    (integer a).natAbs = magnitude a.data := by
  cases sign : a.sign with
  | Minus => simp [integer, sign]
  | NoSign => simp [integer, sign, valid.2.mp sign]
  | Plus => simp [integer, sign]

theorem signed_bits_spec (a : Signed) (valid : Valid a) (bounded : Reportable a.data) :
    ∃ count, num_bigint.bigint.BigInt.bits a = ok count ∧ count.val = (integer a).natAbs.size := by
  simpa only [num_bigint.bigint.BigInt.bits, integer_magnitude a valid] using
    unsigned_bits_spec a.data valid.1 bounded

theorem accepted_magnitude (a : Signed) (valid : Valid a) (bounded : Reportable a.data)
    (count : Std.U64) (reported : num_bigint.bigint.BigInt.bits a = ok count)
    (limit : ℕ) (accepted : count.val ≤ limit) : (integer a).natAbs < 2^limit := by
  obtain ⟨actual, called, meaning⟩ := signed_bits_spec a valid bounded
  have same : actual = count := by rw [reported] at called; exact Result.ok.inj called.symm
  subst actual
  exact Nat.size_le.mp (meaning ▸ accepted)

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.last_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms last_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms len_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.unsigned_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unsigned_bits_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.integer_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_magnitude

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.signed_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_bits_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerBits.accepted_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_magnitude

end Navier.SourceProofs.Barrier.IntegerBits
