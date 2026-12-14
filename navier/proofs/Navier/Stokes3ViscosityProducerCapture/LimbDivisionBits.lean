import Navier.Stokes3ViscosityProducerCapture.LimbProduct
import Navier.Stokes3ViscosityProducerCapture.LimbShift

/-! The exact input bit and quotient bit written by the source long division. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem local_parity (number index offset : Nat) (bounded : offset < 64) :
    ((number / radix ^ index % radix) / 2 ^ offset) % 2 =
      (number / 2 ^ (64 * index + offset)) % 2 := by
  have base : radix = 2 ^ offset * 2 ^ (64 - offset) := by
    rw [← pow_add, Nat.add_sub_of_le bounded.le]
  have even : 2 ∣ 2 ^ (64 - offset) := dvd_pow_self 2 (by omega)
  have quotient := Nat.mod_mul_right_div_self (number / radix ^ index)
    (2 ^ offset) (2 ^ (64 - offset))
  rw [← base] at quotient
  rw [quotient, Nat.mod_mod_of_dvd _ even,
    Nat.div_div_eq_div_mul, LimbShift.radix_power, ← pow_add]

/-- This is the exact source expression that reads the next dividend bit. -/
theorem divide_input_bit_spec (a : Words) (bit : U32) (inside : bit.val < 10240) :
    (do
      let whole ← bit / 64#u32
      let index ← lift (UScalar.cast .Usize whole)
      let word ← Array.index_usize a index
      let offset ← bit % 64#u32
      let shifted ← word >>> offset
      lift (shifted &&& 1#u64)) ⦃ out =>
        out.val = wordsValue a / 2 ^ bit.val % 2 ∧ out.val ≤ 1 ⦄ := by
  obtain ⟨whole, wholeCall, wholeValue⟩ := spec_imp_exists (U32.div_spec bit (y := 64#u32) (by decide))
  let index := UScalar.cast .Usize whole
  have indexValue : index.val = bit.val / 64 := by
    rw [U32.cast_Usize_val_eq]
    simpa using wholeValue
  have indexInside : index.val < (160#usize).val := by
    change index.val < 160
    rw [indexValue]
    omega
  let word := limb a ⟨index.val, indexInside⟩
  have read : Array.index_usize a index = ok word := limb_read a index indexInside
  obtain ⟨offset, offsetCall, offsetValue⟩ := spec_imp_exists (U32.rem_spec bit (y := 64#u32) (by decide))
  have offsetVal : offset.val = bit.val % 64 := by scalar_tac
  have offsetBound : offset.val < 64 := by omega
  obtain ⟨shifted, shiftCall, shiftValue, _⟩ := spec_imp_exists (U64.ShiftRight_spec word offset offsetBound)
  have shiftedVal : shifted.val = word.val / 2 ^ offset.val := by
    simpa only [Nat.shiftRight_eq_div_pow] using shiftValue
  have wordValue : word.val = wordsValue a / radix ^ index.val % radix := by
    have digit := LimbShift.value_digit a.val 160 index.val
    rw [if_pos (by scalar_tac : index.val < 160)] at digit
    rw [show word = a.val[index.val]! from LimbProduct.limb_eq_getElem! a _]
    exact digit.symm
  have value : (shifted &&& 1#u64).val = wordsValue a / 2 ^ bit.val % 2 := by
    rw [UScalar.val_and]
    change (shifted.val &&& (2 ^ 1 - 1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, shiftedVal, wordValue, local_parity _ _ _ offsetBound]
    have exponent : 64 * index.val + offset.val = bit.val := by
      rw [indexValue, offsetVal]
      exact Nat.div_add_mod _ _
    rw [exponent]
  dsimp only [index] at read shiftCall wordValue
  simp only [wholeCall, lift, bind_tc_ok, read, offsetCall, shiftCall, spec_ok]
  exact ⟨value, by rw [value]; omega⟩

private theorem local_zero (number index offset : Nat) (bounded : offset < 64)
    (zero : number % 2 ^ (64 * index + offset + 1) = 0) :
    (number / radix ^ index % radix) % 2 ^ (offset + 1) = 0 := by
  have smallDivides : 2 ^ (offset + 1) ∣ radix := by
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ smallDivides, ← Nat.mod_mul_right_div_self]
  have exponent : radix ^ index * 2 ^ (offset + 1) = 2 ^ (64 * index + offset + 1) := by
    rw [LimbShift.radix_power, ← pow_add, Nat.add_assoc]
  rw [exponent, zero, Nat.zero_div]

private theorem or_next_bit (word offset : Nat) (zero : word % 2 ^ (offset + 1) = 0) :
    word ||| 2 ^ offset = word + 2 ^ offset := by
  have decomposition : word = 2 ^ (offset + 1) * (word / 2 ^ (offset + 1)) := by
    have h := Nat.mod_add_div word (2 ^ (offset + 1))
    omega
  have low : 2 ^ offset < 2 ^ (offset + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have join := Nat.two_pow_add_eq_or_of_lt low (word / 2 ^ (offset + 1))
  rw [← decomposition] at join
  exact join.symm

/-- This is the source bit write, with its absent lower quotient bits retained. -/
theorem divide_set_bit_spec (quotient : Words) (bit : U32) (inside : bit.val < 10240)
    (zero : 2 ^ (bit.val + 1) ∣ wordsValue quotient) :
    (do
      let offset ← bit % 64#u32
      let mask ← 1#u64 <<< offset
      let whole ← bit / 64#u32
      let index ← lift (UScalar.cast .Usize whole)
      let word ← Array.index_usize quotient index
      let merged ← lift (word ||| mask)
      Array.update quotient index merged) ⦃ out =>
        wordsValue out = wordsValue quotient + 2 ^ bit.val ∧ 2 ^ bit.val ∣ wordsValue out ⦄ := by
  obtain ⟨offset, offsetCall, offsetValue⟩ := spec_imp_exists (U32.rem_spec bit (y := 64#u32) (by decide))
  have offsetVal : offset.val = bit.val % 64 := by scalar_tac
  have offsetBound : offset.val < 64 := by omega
  obtain ⟨mask, maskCall, maskValue, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 offset offsetBound)
  have maskVal : mask.val = 2 ^ offset.val := by
    have fits : 2 ^ offset.val < radix := Nat.pow_lt_pow_right (by decide) offsetBound
    simpa only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits,
      show (1#u64).val = 1 from rfl, one_mul, ← show radix = 2 ^ 64 from rfl,
      Nat.mod_eq_of_lt fits] using maskValue
  obtain ⟨whole, wholeCall, wholeValue⟩ := spec_imp_exists (U32.div_spec bit (y := 64#u32) (by decide))
  let index := UScalar.cast .Usize whole
  have indexValue : index.val = bit.val / 64 := by
    rw [U32.cast_Usize_val_eq]
    simpa using wholeValue
  have indexInside : index.val < (160#usize).val := by
    change index.val < 160
    rw [indexValue]
    omega
  let j : Fin (160#usize).val := ⟨index.val, indexInside⟩
  let word := limb quotient j
  have read : Array.index_usize quotient index = ok word := limb_read quotient index indexInside
  have wordValue : word.val = wordsValue quotient / radix ^ index.val % radix := by
    have digit := LimbShift.value_digit quotient.val 160 index.val
    rw [if_pos (by scalar_tac : index.val < 160)] at digit
    rw [show word = quotient.val[index.val]! from LimbProduct.limb_eq_getElem! quotient j]
    exact digit.symm
  have exponent : 64 * index.val + offset.val = bit.val := by
    rw [indexValue, offsetVal]
    exact Nat.div_add_mod _ _
  have localZero : word.val % 2 ^ (offset.val + 1) = 0 := by
    rw [wordValue]
    apply local_zero _ _ _ offsetBound
    rw [exponent]
    exact Nat.mod_eq_zero_of_dvd zero
  let merged := word ||| mask
  have mergedVal : merged.val = word.val + 2 ^ offset.val := by
    rw [UScalar.val_or, maskVal]
    exact or_next_bit _ _ localZero
  have update : Array.update quotient index merged = ok (quotient.set index merged) := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec quotient index merged (by
        change index.val < quotient.val.length
        rw [quotient.length_eq]
        exact indexInside))
    simpa only [same] using call
  have balance := LimbProduct.array_set_balance quotient index merged indexInside
  have weight : 2 ^ offset.val * radix ^ index.val = 2 ^ bit.val := by
    rw [LimbShift.radix_power, ← pow_add, Nat.add_comm, exponent]
  have total : wordsValue (quotient.set index merged) = wordsValue quotient + 2 ^ bit.val := by
    rw [mergedVal] at balance
    change wordsValue (quotient.set index merged) + word.val * radix ^ index.val =
      wordsValue quotient + (word.val + 2 ^ offset.val) * radix ^ index.val at balance
    nlinarith
  have divides : 2 ^ bit.val ∣ wordsValue (quotient.set index merged) := by
    rw [total]
    exact Nat.dvd_add ((Nat.pow_dvd_pow 2 (by omega : bit.val ≤ bit.val + 1)).trans zero) (dvd_refl _)
  dsimp only [merged] at update
  dsimp only [index] at read update
  simp only [offsetCall, bind_tc_ok, maskCall, wholeCall, lift, read, update, spec_ok]
  exact ⟨total, divides⟩

end Navier.Stokes3ViscosityProducerCapture
