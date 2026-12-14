import Navier.Stokes3ViscosityProducerCapture.LimbShiftRight

/-! The source scan and the standard word count remove exactly powers of two. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem zero_low_bits (number count : Nat)
    (zero : ∀ i < count, number.testBit i = false) : number % 2 ^ count = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases inside : i < count
  · simp only [inside, decide_true, zero i inside, Bool.true_and, Nat.zero_testBit]
  · simp only [inside, decide_false, Bool.false_and, Nat.zero_testBit]

private theorem trailing_word_spec (word : U64) (nonzero : word ≠ 0#u64) :
    NavierStokes3ViscosityProducerCapture.core.num.U64.trailing_zeros word ⦃ out =>
      out.val < 64 ∧ 2 ^ out.val ∣ word.val ∧ Odd (word.val / 2 ^ out.val) ⦄ := by
  let bv := BitVec.ofNat 64 word.val
  let count := bv.ctz.toNat
  have bvValue : bv.toNat = word.val := Nat.mod_eq_of_lt word.hmax
  have bvNonzero : bv ≠ (0 : BitVec 64) := by
    intro zero
    have h := congrArg BitVec.toNat zero
    rw [bvValue] at h
    exact nonzero (UScalar.eq_of_val_eq h)
  have countBound : count < 64 := by
    have h := (BitVec.ctz_lt_iff_ne_zero (x := bv)).mpr bvNonzero
    exact h
  have zeros : ∀ i < count, word.val.testBit i = false := by
    intro i before
    have h := BitVec.getLsbD_false_of_lt_ctz (x := bv) before
    simpa only [BitVec.getLsbD, bvValue] using h
  have first : word.val.testBit count = true := by
    have h := BitVec.getLsbD_true_ctz_of_ne_zero bvNonzero
    simpa only [BitVec.getLsbD, bvValue] using h
  have divides : 2 ^ count ∣ word.val := Nat.dvd_of_mod_eq_zero (zero_low_bits word.val count zeros)
  have odd : Odd (word.val / 2 ^ count) := by
    apply Nat.odd_iff.mpr
    rw [Nat.testBit_eq_decide_div_mod_eq] at first
    exact of_decide_eq_true first
  unfold NavierStokes3ViscosityProducerCapture.core.num.U64.trailing_zeros
  simp only [spec_ok]
  change count % 2 ^ 32 < 64 ∧ 2 ^ (count % 2 ^ 32) ∣ word.val ∧
    Odd (word.val / 2 ^ (count % 2 ^ 32))
  rw [Nat.mod_eq_of_lt (by omega : count < 2 ^ 32)]
  exact ⟨countBound, divides, odd⟩

private theorem trailing_scan_spec (a : Words) (nonzero : wordsValue a ≠ 0) :
    trailing_zeros_loop a 0#usize ⦃ index =>
      ∃ inside : index.val < 160, value a.val index.val = 0 ∧
        limb a ⟨index.val, inside⟩ ≠ 0#u64 ⦄ := by
  unfold trailing_zeros_loop
  apply loop.spec_decr_nat
    (measure := fun index : Usize => 160 - index.val)
    (inv := fun index => index.val < 160 ∧ value a.val index.val = 0)
    (post := fun index => ∃ inside : index.val < 160,
      value a.val index.val = 0 ∧ limb a ⟨index.val, inside⟩ ≠ 0#u64)
    (body := fun index => trailing_zeros_loop.body a index)
    (x := 0#usize)
  · intro index invariant
    obtain ⟨inside, zeroPrefix⟩ := invariant
    unfold trailing_zeros_loop.body
    let j : Fin (160#usize).val := ⟨index.val, inside⟩
    have read : Array.index_usize a index = ok (limb a j) := limb_read a index inside
    rw [read, bind_tc_ok]
    by_cases zero : limb a j = 0#u64
    · rw [if_pos zero]
      obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      rw [nextCall, bind_tc_ok, spec_ok]
      have split := value_array_succ a j
      have nextZero : value a.val next.val = 0 := by
        have successor : next.val = index.val + 1 := by scalar_tac
        rw [successor, split, zero, zeroPrefix]
        change 0 + 0 * radix ^ j.val = 0
        rw [zero_mul, zero_add]
      have nextInside : next.val < 160 := by
        have atMost : next.val ≤ 160 := by scalar_tac
        by_contra! notInside
        have same : next.val = 160 := by omega
        apply nonzero
        change value a.val 160 = 0
        simpa only [same] using nextZero
      exact ⟨⟨nextInside, nextZero⟩, by scalar_tac⟩
    · simp only [if_neg zero, spec_ok]
      exact ⟨inside, zeroPrefix, zero⟩
  · exact ⟨by decide, rfl⟩

private theorem strip_first_digit (number index count : Nat) (countBound : count < 64)
    (prefixZero : number % radix ^ index = 0)
    (divides : 2 ^ count ∣ number / radix ^ index % radix)
    (odd : Odd ((number / radix ^ index % radix) / 2 ^ count)) :
    2 ^ (64 * index + count) ∣ number ∧ Odd (number / 2 ^ (64 * index + count)) := by
  have base : radix = 2 ^ count * 2 ^ (64 - count) := by
    rw [← pow_add, Nat.add_sub_of_le countBound.le]
  have baseDivides : 2 ^ count ∣ radix := ⟨2 ^ (64 - count), base⟩
  have wholeDivides : 2 ^ count ∣ number / radix ^ index := by
    apply Nat.dvd_of_mod_eq_zero
    have h := Nat.mod_mod_of_dvd (number / radix ^ index) baseDivides
    rw [Nat.mod_eq_zero_of_dvd divides] at h
    exact h.symm
  have scale : 2 ^ (64 * index + count) = radix ^ index * 2 ^ count := by
    rw [pow_add, pow_mul]
  have globalDivides : 2 ^ (64 * index + count) ∣ number := by
    apply Nat.dvd_of_mod_eq_zero
    rw [scale, Nat.mod_mul, prefixZero, Nat.mod_eq_zero_of_dvd wholeDivides, mul_zero, zero_add]
  have evenScale : 2 ∣ 2 ^ (64 - count) := by
    exact dvd_pow_self 2 (by omega : 64 - count ≠ 0)
  have lowerQuotient : (number / radix ^ index % radix) / 2 ^ count =
      (number / radix ^ index / 2 ^ count) % 2 ^ (64 - count) := by
    rw [base, Nat.mod_mul_right_div_self]
  have parity : (number / radix ^ index / 2 ^ count) % 2 = 1 := by
    have h := Nat.odd_iff.mp odd
    rw [lowerQuotient, Nat.mod_mod_of_dvd _ evenScale] at h
    exact h
  refine ⟨globalDivides, Nat.odd_iff.mpr ?_⟩
  rw [scale, ← Nat.div_div_eq_div_mul]
  exact parity

/-- The actual count removes precisely the leading power of two from a nonzero magnitude. -/
theorem trailing_zeros_spec (a : Words) (nonzero : wordsValue a ≠ 0) :
    trailing_zeros a ⦃ out => out.val < 10240 ∧
      2 ^ out.val ∣ wordsValue a ∧ Odd (wordsValue a / 2 ^ out.val) ⦄ := by
  obtain ⟨index, indexCall, inside, prefixZero, firstNonzero⟩ :=
    spec_imp_exists (trailing_scan_spec a nonzero)
  let word := limb a ⟨index.val, inside⟩
  obtain ⟨count, countCall, countBound, wordDivides, wordOdd⟩ :=
    spec_imp_exists (trailing_word_spec word firstNonzero)
  let index32 := UScalar.cast .U32 index
  have indexValue : index32.val = index.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change index.val < 2 ^ 32
    omega
  obtain ⟨whole, wholeCall, wholeValue⟩ := spec_imp_exists
    (U32.mul_spec (x := index32) (y := 64#u32) (by scalar_tac))
  dsimp only [index32] at wholeCall
  obtain ⟨out, outCall, outValue⟩ := spec_imp_exists
    (U32.add_spec (x := whole) (y := count) (by scalar_tac))
  have exactCount : out.val = 64 * index.val + count.val := by scalar_tac
  have prefixMod : wordsValue a % radix ^ index.val = 0 := by
    change value a.val 160 % radix ^ index.val = 0
    rw [LimbShift.value_mod_prefix _ _ _ inside.le, prefixZero]
  have firstDigit : word.val = wordsValue a / radix ^ index.val % radix := by
    have digit := LimbShift.value_digit a.val 160 index.val
    rw [if_pos inside] at digit
    rw [show word = a.val[index.val]! from LimbProduct.limb_eq_getElem! a _]
    exact digit.symm
  have meaning := strip_first_digit (wordsValue a) index.val count.val countBound prefixMod
    (by simpa only [firstDigit] using wordDivides) (by simpa only [firstDigit] using wordOdd)
  have read : Array.index_usize a index = ok word := limb_read a index inside
  unfold trailing_zeros
  simp only [indexCall, lift, bind_tc_ok, wholeCall, read, countCall, outCall, spec_ok]
  rw [exactCount]
  exact ⟨by omega, meaning⟩

theorem trailing_zeros_successful (a : Words) (nonzero : wordsValue a ≠ 0) (out : U32)
    (called : trailing_zeros a = ok out) :
    out.val < 10240 ∧ 2 ^ out.val ∣ wordsValue a ∧ Odd (wordsValue a / 2 ^ out.val) := by
  have meaning := trailing_zeros_spec a nonzero
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture
