import Navier.Arithmetic.Addition
import Navier.Arithmetic.DecodedProduct
import Navier.Arithmetic.Subtract
import Mathlib.Data.Int.NatAbs
import Navier.Tolerance

/-! Exact signed accumulation shared by residual and endpoint audits. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.signed
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.Arithmetic.Signed

set_option exponentiation.threshold 8192

def scaledFinite (value : binary64.Finite) : Int :=
  if value.negative then -(scaledMagnitude value.magnitude : Int) else scaledMagnitude value.magnitude

def signedWord (word : Std.U64) : Int :=
  if word.val / 2 ^ 63 = 0 then (Word.magnitude word : Int) else -(Word.magnitude word : Int)

theorem decoded_signed (word : Std.U64) (decoded : binary64.Finite)
    (admitted : FiniteDecoded word decoded) : scaledFinite decoded = signedWord word := by
  have magnitude := decoded_magnitude word decoded admitted
  unfold scaledFinite signedWord
  rw [admitted.2]
  by_cases sign : word.val / 2 ^ 63 = 0
  · simp only [sign, ne_eq, not_true_eq_false, false_and, decide_false,
      Bool.false_eq_true, ↓reduceIte, magnitude]
  · rw [if_neg sign]
    by_cases zero : decoded.magnitude.significand.val = 0
    · have empty : scaledMagnitude decoded.magnitude = 0 := by
        simp only [scaledMagnitude, zero, zero_mul]
      have empty_word : Word.magnitude word = 0 := magnitude.symm.trans empty
      have flag : decide (word.val / 2 ^ 63 ≠ 0 ∧ decoded.magnitude.significand.val ≠ 0) = false :=
        decide_eq_false (fun h => h.2 zero)
      simp only [flag, Bool.false_eq_true, ↓reduceIte, empty, empty_word, Int.ofNat_zero, neg_zero]
    · have flag : decide (word.val / 2 ^ 63 ≠ 0 ∧ decoded.magnitude.significand.val ≠ 0) = true :=
        decide_eq_true ⟨sign, zero⟩
      simp only [flag, ↓reduceIte, magnitude]

def sumValue (sum : SignedSum) : Int :=
  (denote sum.positive : Int) - denote sum.negative

def sumSize (sum : SignedSum) : Nat :=
  denote sum.positive + denote sum.negative

theorem add_exact (left right : reference.Register 66#usize)
    (fits : denote left + denote right < radix ^ 66) :
    add left right ⦃ returned => returned.1 = .Ok () ∧ denote returned.2 = denote left + denote right ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := overflowing_add_exact left right fits
  simp! only [add, called, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, spec_ok, true_and]
  exact arithmetic

theorem signed_product_spec (sum : SignedSum) (rate : binary64.Nonnegative)
    (value : binary64.Finite) (subtract : Bool)
    (rate_valid : MagnitudeValid rate) (value_valid : MagnitudeValid value.magnitude)
    (fits : sumSize sum + scaledMagnitude rate * scaledMagnitude value.magnitude < radix ^ 66) :
    SignedSum.product sum rate value subtract ⦃ returned =>
      returned.1 = .Ok () ∧
      sumSize returned.2 = sumSize sum + scaledMagnitude rate * scaledMagnitude value.magnitude ∧
      sumValue returned.2 = sumValue sum +
        (if subtract then -((scaledMagnitude rate : Int) * scaledFinite value)
         else (scaledMagnitude rate : Int) * scaledFinite value) ⦄ := by
  obtain ⟨magnitude, multiplied, arithmetic⟩ := spec_imp_exists (product_spec rate value.magnitude rate_valid value_valid)
  have positive_fits : denote sum.positive + denote magnitude < radix ^ 66 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_lt fits
  have negative_fits : denote sum.negative + denote magnitude < radix ^ 66 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans_lt fits
  obtain ⟨⟨status_pos, positive⟩, positive_call, positive_status, positive_sum⟩ :=
    spec_imp_exists (add_exact sum.positive magnitude positive_fits)
  obtain ⟨⟨status_neg, negative⟩, negative_call, negative_status, negative_sum⟩ :=
    spec_imp_exists (add_exact sum.negative magnitude negative_fits)
  dsimp only at positive_status positive_sum negative_status negative_sum
  subst status_pos
  subst status_neg
  rcases Bool.eq_false_or_eq_true subtract with subtract_flag | subtract_flag <;>
    rcases Bool.eq_false_or_eq_true value.negative with sign | sign <;>
    simp! only [SignedSum.product, binary64.Finite.impl.magnitude,
      binary64.Finite.is_negative, multiplied, bind_tc_ok,
      subtract_flag, sign, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, positive_call, negative_call, bind_tc_ok,
      spec_ok, true_and, sumSize, sumValue, scaledFinite, sign, ↓reduceIte]
  all_goals constructor
  all_goals simp only [positive_sum, negative_sum, arithmetic, Nat.cast_add, Nat.cast_mul]
  all_goals ring

theorem signed_magnitude_spec (sum : SignedSum) :
    SignedSum.magnitude sum ⦃ returned => denote returned = (sumValue sum).natAbs ⦄ := by
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec sum.positive sum.negative)
  change Ordered (denote sum.positive) (denote sum.negative) order at ordered
  unfold SignedSum.magnitude
  rw [compared, bind_tc_ok]
  cases order with
  | lt =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.negative sum.positive (Nat.le_of_lt ordered))
    simp only [bind_tc_ok, ↓reduceIte, subtracted, spec_ok, sumValue]
    rw [Int.natAbs_natCast_sub_natCast_of_le (Nat.le_of_lt ordered)]
    omega
  | eq =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.positive sum.negative (by simp only [Ordered] at ordered; omega))
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok, sumValue]
    rw [Int.natAbs_natCast_sub_natCast_of_ge (by simp only [Ordered] at ordered; omega)]
    omega
  | gt =>
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.positive sum.negative (Nat.le_of_lt ordered))
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, spec_ok, sumValue]
    rw [Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_lt ordered)]
    omega

theorem signed_magnitude_bound (sum : SignedSum) : (sumValue sum).natAbs ≤ sumSize sum := by
  unfold sumValue sumSize
  by_cases order : denote sum.negative ≤ denote sum.positive
  · rw [Int.natAbs_natCast_sub_natCast_of_ge order]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega

def emptySum : SignedSum :=
  ⟨⟨Array.repeat 66#usize 0#u64⟩, ⟨Array.repeat 66#usize 0#u64⟩⟩

theorem empty_sum_size : sumSize emptySum = 0 := by
  have zero := Tolerance.value_repeat_zero (N := 66#usize) 66 (by decide)
  change value (Array.repeat 66#usize 0#u64).val 66 + value (Array.repeat 66#usize 0#u64).val 66 = 0
  rw [zero]

theorem empty_sum_value : sumValue emptySum = 0 := by
  unfold sumValue emptySum
  exact sub_self _

theorem product_bounded (sum : SignedSum) (count : Nat)
    (prior : sumSize sum ≤ count * 2 ^ 4196) (rate : binary64.Nonnegative)
    (value : binary64.Finite) (subtract : Bool)
    (rate_valid : MagnitudeValid rate) (value_valid : MagnitudeValid value.magnitude)
    (capacity : (count + 1) * 2 ^ 4196 < radix ^ 66) :
    ∃ next, SignedSum.product sum rate value subtract = ok (.Ok (), next) ∧
      sumSize next ≤ (count + 1) * 2 ^ 4196 ∧
      sumValue next = sumValue sum +
        (if subtract then -((scaledMagnitude rate : Int) * scaledFinite value)
         else (scaledMagnitude rate : Int) * scaledFinite value) := by
  have term := product_bound rate value.magnitude rate_valid value_valid
  have size : sumSize sum + scaledMagnitude rate * scaledMagnitude value.magnitude ≤
      (count + 1) * 2 ^ 4196 := by
    calc
      _ ≤ count * 2 ^ 4196 + 2 ^ 4196 := Nat.add_le_add prior (Nat.le_of_lt term)
      _ = _ := by ring
  obtain ⟨⟨status, next⟩, called, success, magnitude, arithmetic⟩ := spec_imp_exists
    (signed_product_spec sum rate value subtract rate_valid value_valid (size.trans_lt capacity))
  dsimp only at success magnitude arithmetic
  subst status
  exact ⟨next, called, by rw [magnitude]; exact size, arithmetic⟩

end Navier.SourceProofs.Arithmetic.Signed

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.scaledFinite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.scaledFinite

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.signedWord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.signedWord

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.decoded_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.decoded_signed

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.sumValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.sumValue

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.sumSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.sumSize

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.add_exact

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.signed_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.signed_product_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.signed_magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.signed_magnitude_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.signed_magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.signed_magnitude_bound

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.emptySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.emptySum

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.empty_sum_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.empty_sum_size

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.empty_sum_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.empty_sum_value

/-- info: 'Navier.SourceProofs.Arithmetic.Signed.product_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Signed.product_bounded
