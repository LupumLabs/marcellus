import Max.Generated.CompactSource
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-! Binary64 word order and the extracted compact tolerance predicate. -/

namespace Max.CompactBinary64

open Aeneas Aeneas.Std Result

private def magnitudeWord (word : U64) : U64 := word &&& 9223372036854775807#u64
private def signMask : U64 := 9223372036854775808#u64

def magnitudeCode (word : U64) : Nat := (magnitudeWord word).val
def isNegative (word : U64) : Bool := word.bv.msb
def opposite (word : U64) : U64 := word ^^^ signMask

theorem magnitudeCode_eq (word : U64) : magnitudeCode word = word.val % 2 ^ 63 := by
  change (word.bv &&& 9223372036854775807#64).toNat = word.bv.toNat % 2 ^ 63
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod word.bv.toNat 63

private theorem signMask_bit (i : Nat) : signMask.bv.getLsbD i = decide (63 = i) := by
  have mask : signMask.bv = BitVec.twoPow 64 63 := rfl
  rw [mask, BitVec.getLsbD_twoPow]
  rfl

private theorem signWord_cases (word : U64) :
    word &&& signMask = if isNegative word then signMask else 0#u64 := by
  apply U64.bv_eq_imp_eq
  rw [UScalar.bv_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases hi : 63 = i
  · subst i
    simp only [BitVec.getLsbD_and, signMask_bit, decide_true, Bool.and_true]
    have last : isNegative word = word.bv.getLsbD 63 := BitVec.msb_eq_getLsbD_last _
    rw [last]
    cases word.bv.getLsbD 63
    · rfl
    · simp only [if_true, signMask_bit, decide_true]
  · simp only [BitVec.getLsbD_and, signMask_bit, hi, decide_false, Bool.and_false]
    split <;> simp [signMask_bit, hi]

private theorem signWord_eq (left right : U64) :
    (left &&& signMask = right &&& signMask) ↔ isNegative left = isNegative right := by
  rw [signWord_cases, signWord_cases]
  cases isNegative left <;> cases isNegative right <;> simp [signMask]

theorem magnitudeCode_opposite (word : U64) : magnitudeCode (opposite word) = magnitudeCode word := by
  suffices h : magnitudeWord (opposite word) = magnitudeWord word from congrArg UScalar.val h
  apply U64.bv_eq_imp_eq
  simp only [magnitudeWord, opposite, UScalar.bv_xor, UScalar.bv_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases hi : 63 = i
  · subst i
    simp
  · simp [signMask_bit, hi]

theorem isNegative_opposite (word : U64) : isNegative (opposite word) = !isNegative word := by
  have bitview : (opposite word).bv = word.bv ^^^ signMask.bv := UScalar.bv_xor _ _
  unfold isNegative
  rw [bitview, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
  change (word.bv ^^^ signMask.bv).getLsbD 63 = !word.bv.getLsbD 63
  simp only [BitVec.getLsbD_xor, signMask_bit, decide_true, Bool.xor_true]

private theorem magnitudeWord_eq_iff (left right : U64) :
    magnitudeWord left = magnitudeWord right ↔ magnitudeCode left = magnitudeCode right :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private theorem magnitudeWord_ne_zero_iff (word : U64) :
    magnitudeWord word ≠ 0#u64 ↔ magnitudeCode word ≠ 0 := by
  change magnitudeWord word ≠ 0#u64 ↔ magnitudeCode word ≠ (0#u64 : U64).val
  exact not_congr ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

/-- The result of the actual extracted predicate on all three 64-bit words. -/
theorem execution (high low tolerance : U64) :
    MaxCompactSource.sum.compact.exceeds high low tolerance = ok (decide (
      magnitudeCode tolerance < magnitudeCode high ∨
      (magnitudeCode high = magnitudeCode tolerance ∧ magnitudeCode low ≠ 0 ∧
        isNegative high = isNegative low))) := by
  simp only [MaxCompactSource.sum.compact.exceeds, lift, bind_tc_ok]
  change (if magnitudeWord high = magnitudeWord tolerance then
    if magnitudeWord low != 0#u64 then ok (decide (high &&& signMask = low &&& signMask))
    else ok false
    else ok (decide (magnitudeCode tolerance < magnitudeCode high))) = _
  simp only [magnitudeWord_eq_iff, bne_iff_ne, magnitudeWord_ne_zero_iff, signWord_eq]
  by_cases tie : magnitudeCode high = magnitudeCode tolerance
  · by_cases nonzero : magnitudeCode low = 0 <;> simp [tie, nonzero]
  · simp [tie]

private def radix : Nat := 4503599627370496

private def units (exponent fraction : Nat) : Nat :=
  (if exponent = 0 then fraction else radix + fraction) * 2 ^ (exponent - 1)

private def magnitudeUnits (code : Nat) : Nat := units (code / radix) (code % radix)

/-- Finite encodings exclude the exponent reserved for infinities and NaNs. -/
def FiniteWord (word : U64) : Prop := magnitudeCode word < 2047 * radix

/-- The exact signed integer measured in units of the minimum binary64 subnormal. -/
def valueUnits (word : U64) : Int :=
  let magnitude : Int := magnitudeUnits (magnitudeCode word)
  if isNegative word then -magnitude else magnitude

private theorem magnitudeUnits_strictMono : StrictMono magnitudeUnits := by
  apply strictMono_nat_of_lt_succ
  intro code
  let exponent := code / radix
  let fraction := code % radix
  have radix_pos : 0 < radix := by decide
  have fraction_lt : fraction < radix := Nat.mod_lt _ radix_pos
  have code_eq : radix * exponent + fraction = code := Nat.div_add_mod code radix
  change units exponent fraction < units ((code + 1) / radix) ((code + 1) % radix)
  by_cases rollover : fraction + 1 = radix
  · have next_code : code + 1 = radix * (exponent + 1) + 0 := by
      calc
        code + 1 = radix * exponent + (fraction + 1) := by rw [← Nat.add_assoc, code_eq]
        _ = _ := by rw [rollover, Nat.mul_add, Nat.mul_one, Nat.add_zero]
    rw [next_code, Nat.mul_add_div radix_pos, Nat.mul_add_mod, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
    unfold units
    by_cases h : exponent = 0
    · simp [h]
      exact fraction_lt
    · simp only [h, if_false, Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.add_zero]
      have pow_eq : 2 ^ exponent = 2 ^ (exponent - 1) * 2 := by
        calc
          2 ^ exponent = 2 ^ (exponent - 1 + 1) :=
            congrArg (fun n : Nat => 2 ^ n) (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)).symm
          _ = _ := Nat.pow_succ _ _
      rw [pow_eq, Nat.mul_comm (2 ^ (exponent - 1)) 2, ← Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
  · have next_lt : fraction + 1 < radix := by omega
    have next_code : code + 1 = radix * exponent + (fraction + 1) := by
      rw [← Nat.add_assoc, code_eq]
    rw [next_code, Nat.mul_add_div radix_pos, Nat.mul_add_mod, Nat.div_eq_of_lt next_lt,
      Nat.mod_eq_of_lt next_lt, Nat.add_zero]
    unfold units
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    split <;> omega

private theorem magnitudeUnits_zero : magnitudeUnits 0 = 0 := by decide

theorem valueUnits_opposite (word : U64) : valueUnits (opposite word) = -valueUnits word := by
  simp only [valueUnits, magnitudeCode_opposite, isNegative_opposite]
  cases isNegative word <;> simp

theorem finite_opposite (word : U64) : FiniteWord (opposite word) ↔ FiniteWord word := by
  simp [FiniteWord, magnitudeCode_opposite]

theorem abs_valueUnits (word : U64) : |valueUnits word| = magnitudeUnits (magnitudeCode word) := by
  cases h : isNegative word <;> simp [valueUnits, h]

/-- Decode the magnitude from the 11 exponent bits and 52 fraction bits. -/
theorem natAbs_valueUnits_fields (word : U64) :
    (valueUnits word).natAbs =
      let exponent := (word.val / 2 ^ 52) % 2 ^ 11
      let fraction := word.val % 2 ^ 52
      (if exponent = 0 then fraction else 2 ^ 52 + fraction) * 2 ^ (exponent - 1) := by
  have absolute := abs_valueUnits word
  rw [Int.abs_eq_natAbs, Int.ofNat_inj] at absolute
  rw [absolute, magnitudeUnits, magnitudeCode_eq]
  change units (word.val % 2 ^ 63 / 2 ^ 52) (word.val % 2 ^ 63 % 2 ^ 52) = _
  rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rfl

theorem abs_lt_iff_code_lt (left right : U64) :
    |valueUnits left| < |valueUnits right| ↔ magnitudeCode left < magnitudeCode right := by
  rw [abs_valueUnits, abs_valueUnits, Int.ofNat_lt]
  exact magnitudeUnits_strictMono.lt_iff_lt

theorem abs_eq_iff_code_eq (left right : U64) :
    |valueUnits left| = |valueUnits right| ↔ magnitudeCode left = magnitudeCode right := by
  simp only [abs_valueUnits, Int.ofNat_inj]
  exact magnitudeUnits_strictMono.injective.eq_iff

private theorem magnitudeUnits_pos_iff (code : Nat) : 0 < magnitudeUnits code ↔ code ≠ 0 := by
  simpa only [magnitudeUnits_zero, Nat.pos_iff_ne_zero] using
    (magnitudeUnits_strictMono.lt_iff_lt (a := 0) (b := code))

theorem valueUnits_zero_iff (word : U64) : valueUnits word = 0 ↔ magnitudeCode word = 0 := by
  have hm : magnitudeUnits (magnitudeCode word) = 0 ↔ magnitudeCode word = 0 := by
    rw [← magnitudeUnits_zero]
    exact magnitudeUnits_strictMono.injective.eq_iff
  cases h : isNegative word <;> simp [valueUnits, h, hm]

theorem valueUnits_pos_iff (word : U64) :
    0 < valueUnits word ↔ magnitudeCode word ≠ 0 ∧ isNegative word = false := by
  cases h : isNegative word <;> simp [valueUnits, h, magnitudeUnits_pos_iff]

theorem valueUnits_neg_iff (word : U64) :
    valueUnits word < 0 ↔ magnitudeCode word ≠ 0 ∧ isNegative word = true := by
  cases h : isNegative word <;> simp [valueUnits, h, magnitudeUnits_pos_iff]

end Max.CompactBinary64
