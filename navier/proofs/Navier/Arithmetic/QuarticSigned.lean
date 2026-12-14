import Navier.Arithmetic.QuarticProduct

/-! Signed source accumulation for the fixed quartic evaluator.
Validity includes the widened i16 coefficient bound; no source authority is added. -/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.QuarticCapacity
open reference.quartic

namespace Navier.SourceProofs.Arithmetic.QuarticSigned

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 20000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def factor (term : Decoded) (index : Fin 4) : binary64.Finite :=
  term.factors.val[index.val]'(by simp)

def TermValid (term : Decoded) : Prop :=
  MagnitudeValid (factor term 0).magnitude ∧ MagnitudeValid (factor term 1).magnitude ∧
    MagnitudeValid (factor term 2).magnitude ∧ MagnitudeValid (factor term 3).magnitude ∧
    term.coefficient.val ≤ 2 ^ 15

def termMagnitude (term : Decoded) : Nat :=
  term.coefficient.val * quarticMagnitude (factor term 0).magnitude (factor term 1).magnitude
    (factor term 2).magnitude (factor term 3).magnitude

def termValue (term : Decoded) : Int :=
  let product := (term.coefficient.val : Int) * scaledFinite (factor term 0) * scaledFinite (factor term 1) *
    scaledFinite (factor term 2) * scaledFinite (factor term 3)
  if term.negative then -product else product

def sumValue (sum : reference.quartic.SignedSum) : Int :=
  (denote sum.positive : Int) - denote sum.negative

def sumSize (sum : reference.quartic.SignedSum) : Nat :=
  denote sum.positive + denote sum.negative

def emptySum : reference.quartic.SignedSum :=
  ⟨⟨Array.repeat 132#usize 0#u64⟩, ⟨Array.repeat 132#usize 0#u64⟩⟩

theorem empty_sum_size : sumSize emptySum = 0 := by
  have zero := Tolerance.value_repeat_zero (N := 132#usize) 132 (by decide)
  change value (Array.repeat 132#usize 0#u64).val 132 + value (Array.repeat 132#usize 0#u64).val 132 = 0
  rw [zero]

theorem empty_sum_value : sumValue emptySum = 0 := by
  unfold sumValue emptySum
  exact sub_self _

theorem sum_initial (admitted : Admitted) :
    Admitted.sum admitted = Admitted.sum_loop admitted emptySum 0#usize := by
  unfold Admitted.sum emptySum
  rfl

theorem zero_term_valid : TermValid Decoded.ZERO := by
  norm_num [TermValid, factor, Decoded.ZERO, Array.repeat,
    NavierQuarticSource.binary64.Finite.ZERO, MagnitudeValid]

theorem zero_term_magnitude : termMagnitude Decoded.ZERO = 0 := by
  simp [termMagnitude, Decoded.ZERO]

theorem zero_term_value : termValue Decoded.ZERO = 0 := by
  simp [termValue, Decoded.ZERO]

theorem term_magnitude_bound (term : Decoded) (valid : TermValid term) :
    termMagnitude term < 2 ^ 8407 :=
  weighted_bound _ _ _ _ valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 _ valid.2.2.2.2

private theorem scaled_finite_natAbs (value : binary64.Finite) :
    (scaledFinite value).natAbs = scaledMagnitude value.magnitude := by
  unfold scaledFinite
  split <;> simp

theorem term_value_natAbs (term : Decoded) : (termValue term).natAbs = termMagnitude term := by
  unfold termValue
  split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
    scaled_finite_natAbs, termMagnitude, quarticMagnitude] <;> ring

theorem sum_magnitude_bound (sum : reference.quartic.SignedSum) : (sumValue sum).natAbs ≤ sumSize sum := by
  unfold sumValue sumSize
  by_cases order : denote sum.negative ≤ denote sum.positive
  · rw [Int.natAbs_natCast_sub_natCast_of_ge order]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega

theorem add_exact (left right : reference.Register 132#usize)
    (fits : denote left + denote right < radix ^ 132) :
    reference.quartic.add left right ⦃ returned =>
      returned.1 = .Ok () ∧ denote returned.2 = denote left + denote right ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := overflowing_add_exact left right fits
  simp! only [reference.quartic.add, QuarticShared.addition, called, bind_tc_ok,
    Bool.false_eq_true, ↓reduceIte, spec_ok, true_and]
  exact arithmetic

private theorem read_factor (term : Decoded) (index : Std.Usize) (inside : index.val < 4) :
    Array.index_usize term.factors index = ok (factor term ⟨index.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec term.factors index (by simpa using inside))
  have value_same : value = factor term ⟨index.val, inside⟩ := by simpa only [factor] using same
  simpa only [value_same] using called

theorem term_spec (sum : reference.quartic.SignedSum) (term : Decoded) (valid : TermValid term)
    (fits : sumSize sum + termMagnitude term < radix ^ 132) :
    reference.quartic.SignedSum.term sum term ⦃ returned =>
      returned.1 = .Ok () ∧ sumSize returned.2 = sumSize sum + termMagnitude term ∧
      sumValue returned.2 = sumValue sum + termValue term ⦄ := by
  have first_read : Array.index_usize term.factors 0#usize = ok (factor term 0) := read_factor term _ (by decide)
  have second_read : Array.index_usize term.factors 1#usize = ok (factor term 1) := read_factor term _ (by decide)
  have third_read : Array.index_usize term.factors 2#usize = ok (factor term 2) := read_factor term _ (by decide)
  have fourth_read : Array.index_usize term.factors 3#usize = ok (factor term 3) := read_factor term _ (by decide)
  obtain ⟨magnitude, multiplied, arithmetic⟩ := spec_imp_exists
    (QuarticProduct.product_spec (factor term 0).magnitude (factor term 1).magnitude
      (factor term 2).magnitude (factor term 3).magnitude term.coefficient
      valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2)
  have positive_fits : denote sum.positive + denote magnitude < radix ^ 132 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_lt fits
  have negative_fits : denote sum.negative + denote magnitude < radix ^ 132 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans_lt fits
  obtain ⟨⟨positive_status, positive⟩, positive_call, positive_success, positive_sum⟩ :=
    spec_imp_exists (add_exact sum.positive magnitude positive_fits)
  obtain ⟨⟨negative_status, negative⟩, negative_call, negative_success, negative_sum⟩ :=
    spec_imp_exists (add_exact sum.negative magnitude negative_fits)
  dsimp only at positive_success positive_sum negative_success negative_sum
  subst positive_status
  subst negative_status
  rcases Bool.eq_false_or_eq_true term.negative with coefficient_sign | coefficient_sign <;>
    rcases Bool.eq_false_or_eq_true (factor term 0).negative with sign0 | sign0 <;>
    rcases Bool.eq_false_or_eq_true (factor term 1).negative with sign1 | sign1 <;>
    rcases Bool.eq_false_or_eq_true (factor term 2).negative with sign2 | sign2 <;>
    rcases Bool.eq_false_or_eq_true (factor term 3).negative with sign3 | sign3 <;>
    simp! only [reference.quartic.SignedSum.term, first_read, second_read, third_read, fourth_read,
      binary64.Finite.impl.magnitude, binary64.Finite.is_negative, multiplied, bind_tc_ok,
      coefficient_sign, sign0, sign1, sign2, sign3,
      Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, positive_call, negative_call, spec_ok, true_and,
      sumSize, sumValue, termValue, scaledFinite, ↓reduceIte]
  all_goals constructor
  all_goals simp only [positive_sum, negative_sum, arithmetic, termMagnitude, quarticMagnitude,
    Nat.cast_add, Nat.cast_mul]
  all_goals ring

theorem term_bounded (sum : reference.quartic.SignedSum) (count : Nat)
    (prior : sumSize sum ≤ count * 2 ^ 8407) (term : Decoded) (valid : TermValid term)
    (within : count < 46) :
    ∃ next, reference.quartic.SignedSum.term sum term = ok (.Ok (), next) ∧
      sumSize next ≤ (count + 1) * 2 ^ 8407 ∧ sumValue next = sumValue sum + termValue term := by
  have magnitude := term_magnitude_bound term valid
  have size := prefix_update_bound prior magnitude
  have capacity := (prefix_update_capacity prior magnitude within).2
  obtain ⟨⟨status, next⟩, called, success, exact_size, exact_value⟩ :=
    spec_imp_exists (term_spec sum term valid capacity)
  dsimp only at success exact_size exact_value
  subst status
  exact ⟨next, called, by rw [exact_size]; exact size.le, exact_value⟩

theorem zero_register_value : denote (reference.Register.ZERO 132#usize) = 0 := by
  unfold reference.Register.ZERO denote
  exact Tolerance.value_repeat_zero (N := 132#usize) 132 (by decide)

theorem finish_spec (sum : reference.quartic.SignedSum) :
    reference.quartic.SignedSum.finish sum ⦃ returned =>
      denote returned.2 = (sumValue sum).natAbs ∧
      (if returned.1 then -(denote returned.2 : Int) else denote returned.2) = sumValue sum ∧
      returned.1 = decide (sumValue sum < 0) ⦄ := by
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec sum.positive sum.negative)
  change Ordered (denote sum.positive) (denote sum.negative) order at ordered
  unfold reference.quartic.SignedSum.finish
  rw [QuarticShared.comparison, compared, bind_tc_ok]
  cases order with
  | lt =>
    change denote sum.positive < denote sum.negative at ordered
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.negative sum.positive ordered.le)
    have negative : sumValue sum < 0 := by unfold sumValue; omega
    simp only [QuarticShared.subtraction, subtracted, bind_tc_ok, spec_ok,
      ↓reduceIte, decide_eq_true negative]
    refine ⟨?_, ?_, trivial⟩
    · unfold sumValue
      rw [Int.natAbs_natCast_sub_natCast_of_le ordered.le]
      omega
    · unfold sumValue
      omega
  | eq =>
    change denote sum.positive = denote sum.negative at ordered
    simp [spec_ok, zero_register_value, sumValue, ordered]
  | gt =>
    change denote sum.negative < denote sum.positive at ordered
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.positive sum.negative ordered.le)
    have nonnegative : ¬sumValue sum < 0 := by unfold sumValue; omega
    simp only [QuarticShared.subtraction, subtracted, bind_tc_ok, spec_ok,
      Bool.false_eq_true, ↓reduceIte, decide_eq_false nonnegative]
    refine ⟨?_, ?_, trivial⟩
    · unfold sumValue
      rw [Int.natAbs_natCast_sub_natCast_of_ge ordered.le]
      omega
    · unfold sumValue
      omega

end Navier.SourceProofs.Arithmetic.QuarticSigned
