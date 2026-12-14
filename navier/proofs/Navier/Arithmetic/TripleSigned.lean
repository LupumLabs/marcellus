import Navier.Arithmetic.TripleProduct

/-!
Exact signed accumulation for the actual three-factor reference implementation.
Term validity and capacity are explicit premises. Row admission and enumeration
are proved separately; these results do not confer solver or installation authority.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.TripleCapacity
open reference.triple

namespace Navier.SourceProofs.Arithmetic.TripleSigned

set_option exponentiation.threshold 8192

def factor (term : Decoded) (index : Fin 3) : binary64.Finite :=
  term.factors.val[index.val]'(by simp)

def TermValid (term : Decoded) : Prop :=
  MagnitudeValid (factor term 0).magnitude ∧ MagnitudeValid (factor term 1).magnitude ∧
    MagnitudeValid (factor term 2).magnitude

def termMagnitude (term : Decoded) : Nat :=
  tripleMagnitude (factor term 0).magnitude (factor term 1).magnitude (factor term 2).magnitude

def termValue (term : Decoded) : Int :=
  let product := scaledFinite (factor term 0) * scaledFinite (factor term 1) * scaledFinite (factor term 2)
  if term.subtract then -product else product

def sumValue (sum : reference.triple.SignedSum) : Int :=
  (denote sum.positive : Int) - denote sum.negative

def sumSize (sum : reference.triple.SignedSum) : Nat :=
  denote sum.positive + denote sum.negative

def emptySum : reference.triple.SignedSum :=
  ⟨⟨Array.repeat 99#usize 0#u64⟩, ⟨Array.repeat 99#usize 0#u64⟩⟩

theorem empty_sum_size : sumSize emptySum = 0 := by
  have zero := Tolerance.value_repeat_zero (N := 99#usize) 99 (by decide)
  change value (Array.repeat 99#usize 0#u64).val 99 + value (Array.repeat 99#usize 0#u64).val 99 = 0
  rw [zero]

theorem empty_sum_value : sumValue emptySum = 0 := by
  unfold sumValue emptySum
  exact sub_self _

/-- The source sum starts from these identical zero registers. -/
theorem sum_initial (admitted : Admitted) :
    Admitted.sum admitted = Admitted.sum_loop admitted emptySum 0#usize := by
  unfold Admitted.sum emptySum
  rfl

theorem zero_term_valid : TermValid Decoded.ZERO := by
  norm_num [TermValid, factor, Decoded.ZERO, Array.repeat, binary64.Finite.ZERO, MagnitudeValid]

theorem zero_term_magnitude : termMagnitude Decoded.ZERO = 0 := by
  norm_num [termMagnitude, tripleMagnitude, scaledMagnitude, factor, Decoded.ZERO,
    Array.repeat, binary64.Finite.ZERO]

theorem zero_term_value : termValue Decoded.ZERO = 0 := by
  norm_num [termValue, scaledFinite, scaledMagnitude, factor, Decoded.ZERO,
    Array.repeat, binary64.Finite.ZERO]

theorem term_magnitude_bound (term : Decoded) (valid : TermValid term) :
    termMagnitude term < 2 ^ 6294 := triple_bound _ _ _ valid.1 valid.2.1 valid.2.2

private theorem scaled_finite_natAbs (value : binary64.Finite) :
    (scaledFinite value).natAbs = scaledMagnitude value.magnitude := by
  unfold scaledFinite
  split <;> simp

theorem term_value_natAbs (term : Decoded) : (termValue term).natAbs = termMagnitude term := by
  unfold termValue
  split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, scaled_finite_natAbs, termMagnitude, tripleMagnitude]

theorem sum_magnitude_bound (sum : reference.triple.SignedSum) : (sumValue sum).natAbs ≤ sumSize sum := by
  unfold sumValue sumSize
  by_cases order : denote sum.negative ≤ denote sum.positive
  · rw [Int.natAbs_natCast_sub_natCast_of_ge order]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega)]
    omega

theorem add_exact (left right : reference.Register 99#usize)
    (fits : denote left + denote right < radix ^ 99) :
    reference.triple.add left right ⦃ returned =>
      returned.1 = .Ok () ∧ denote returned.2 = denote left + denote right ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := overflowing_add_exact left right fits
  simp! only [reference.triple.add, called, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
    spec_ok, true_and]
  exact arithmetic

private theorem read_factor (term : Decoded) (index : Std.Usize) (inside : index.val < 3) :
    Array.index_usize term.factors index = ok (factor term ⟨index.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec term.factors index (by simpa using inside))
  have value_same : value = factor term ⟨index.val, inside⟩ := by
    simpa only [factor] using same
  simpa only [value_same] using called

/-- The actual XOR/subtraction branch adds precisely one triple magnitude and
the product of all three finite signed integers, with the requested subtraction. -/
theorem term_spec (sum : reference.triple.SignedSum) (term : Decoded) (valid : TermValid term)
    (fits : sumSize sum + termMagnitude term < radix ^ 99) :
    reference.triple.SignedSum.term sum term ⦃ returned =>
      returned.1 = .Ok () ∧ sumSize returned.2 = sumSize sum + termMagnitude term ∧
      sumValue returned.2 = sumValue sum + termValue term ⦄ := by
  have first_read : Array.index_usize term.factors 0#usize = ok (factor term 0) :=
    read_factor term 0#usize (by decide)
  have second_read : Array.index_usize term.factors 1#usize = ok (factor term 1) :=
    read_factor term 1#usize (by decide)
  have third_read : Array.index_usize term.factors 2#usize = ok (factor term 2) :=
    read_factor term 2#usize (by decide)
  obtain ⟨magnitude, multiplied, arithmetic⟩ := spec_imp_exists
    (TripleProduct.product_spec (factor term 0).magnitude (factor term 1).magnitude
      (factor term 2).magnitude valid.1 valid.2.1 valid.2.2)
  have positive_fits : denote sum.positive + denote magnitude < radix ^ 99 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_right _ _) _).trans_lt fits
  have negative_fits : denote sum.negative + denote magnitude < radix ^ 99 := by
    rw [arithmetic]
    exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans_lt fits
  obtain ⟨⟨positive_status, positive⟩, positive_call, positive_success, positive_sum⟩ :=
    spec_imp_exists (add_exact sum.positive magnitude positive_fits)
  obtain ⟨⟨negative_status, negative⟩, negative_call, negative_success, negative_sum⟩ :=
    spec_imp_exists (add_exact sum.negative magnitude negative_fits)
  dsimp only at positive_success positive_sum negative_success negative_sum
  subst positive_status
  subst negative_status
  rcases Bool.eq_false_or_eq_true term.subtract with subtract_flag | subtract_flag <;>
    rcases Bool.eq_false_or_eq_true (factor term 0).negative with sign0 | sign0 <;>
    rcases Bool.eq_false_or_eq_true (factor term 1).negative with sign1 | sign1 <;>
    rcases Bool.eq_false_or_eq_true (factor term 2).negative with sign2 | sign2 <;>
    simp! only [reference.triple.SignedSum.term, first_read, second_read, third_read,
      binary64.Finite.impl.magnitude, binary64.Finite.is_negative, multiplied, bind_tc_ok,
      subtract_flag, sign0, sign1, sign2, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, positive_call, negative_call, spec_ok, true_and,
      sumSize, sumValue, termValue, scaledFinite, ↓reduceIte]
  all_goals constructor
  all_goals simp only [positive_sum, negative_sum, arithmetic, termMagnitude, tripleMagnitude,
    Nat.cast_add, Nat.cast_mul]
  all_goals ring

/-- Convenient source-call update for the explicit seventeen-term budget. -/
theorem term_bounded (sum : reference.triple.SignedSum) (count : Nat)
    (prior : sumSize sum ≤ count * 2 ^ 6294) (term : Decoded) (valid : TermValid term)
    (within : count < 17) :
    ∃ next, reference.triple.SignedSum.term sum term = ok (.Ok (), next) ∧
      sumSize next ≤ (count + 1) * 2 ^ 6294 ∧ sumValue next = sumValue sum + termValue term := by
  have magnitude := term_magnitude_bound term valid
  have size := prefix_update_bound prior magnitude
  have capacity := (prefix_update_capacity prior magnitude within).2
  obtain ⟨⟨status, next⟩, called, success, exact_size, exact_value⟩ :=
    spec_imp_exists (term_spec sum term valid capacity)
  dsimp only at success exact_size exact_value
  subst status
  exact ⟨next, called, by rw [exact_size]; exact size.le, exact_value⟩

theorem zero_register_value : denote (reference.Register.ZERO 99#usize) = 0 := by
  unfold reference.Register.ZERO denote
  exact Tolerance.value_repeat_zero (N := 99#usize) 99 (by decide)

/-- Actual comparison and subtraction return the exact magnitude, signed value,
and canonical sign of every 99-limb signed sum. -/
theorem finish_spec (sum : reference.triple.SignedSum) :
    reference.triple.SignedSum.finish sum ⦃ returned =>
      denote returned.2 = (sumValue sum).natAbs ∧
      (if returned.1 then -(denote returned.2 : Int) else denote returned.2) = sumValue sum ∧
      returned.1 = decide (sumValue sum < 0) ⦄ := by
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (Arithmetic.compare_spec sum.positive sum.negative)
  change Ordered (denote sum.positive) (denote sum.negative) order at ordered
  unfold reference.triple.SignedSum.finish
  rw [compared, bind_tc_ok]
  cases order with
  | lt =>
    change denote sum.positive < denote sum.negative at ordered
    obtain ⟨result, subtracted, arithmetic⟩ := spec_imp_exists
      (subtract_exact sum.negative sum.positive ordered.le)
    have negative : sumValue sum < 0 := by unfold sumValue; omega
    simp only [subtracted, bind_tc_ok, spec_ok, ↓reduceIte, decide_eq_true negative]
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
    simp only [subtracted, bind_tc_ok, spec_ok, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false nonnegative]
    refine ⟨?_, ?_, trivial⟩
    · unfold sumValue
      rw [Int.natAbs_natCast_sub_natCast_of_ge ordered.le]
      omega
    · unfold sumValue
      omega

end Navier.SourceProofs.Arithmetic.TripleSigned

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.factor

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.TermValid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.TermValid

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.termMagnitude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.termMagnitude

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.termValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.termValue

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.sumValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.sumValue

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.sumSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.sumSize

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.emptySum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.emptySum

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.empty_sum_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.empty_sum_size

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.empty_sum_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.empty_sum_value

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.sum_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.sum_initial

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_valid

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_magnitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_magnitude

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.zero_term_value

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.term_magnitude_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.term_magnitude_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.term_value_natAbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.term_value_natAbs

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.sum_magnitude_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.sum_magnitude_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.add_exact

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.term_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.term_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.term_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.term_bounded

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.zero_register_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.zero_register_value

/--
info: 'Navier.SourceProofs.Arithmetic.TripleSigned.finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleSigned.finish_spec
