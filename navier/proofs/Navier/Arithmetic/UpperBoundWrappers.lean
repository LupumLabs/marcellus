import Navier.Arithmetic.UpperBoundSearch
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Subtract

/-! Canonical admission and exact operands for native upper-bound arithmetic. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBoundWrappers

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem unsigned_finite (word : Std.U64) (finite : Word.exponent word < 2047) :
    FiniteWord (unsigned word) := by
  have bounded : (unsigned word).val < 2 ^ 63 := by rw [unsigned_value]; exact Nat.mod_lt _ (by decide)
  have quotient : (unsigned word).val / 2 ^ 52 < 2 ^ 11 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mpr (by simpa using bounded)
  have exponent : (unsigned word).val / 2 ^ 52 < 2047 := by
    have unsigned_bound : Word.exponent (unsigned word) < 2047 := by
      rw [unsigned_exponent]
      exact finite
    simpa only [Word.exponent, Nat.mod_eq_of_lt quotient] using unsigned_bound
  have bound := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp exponent
  unfold FiniteWord
  omega

theorem from_bits_spec (word : Std.U64) :
    reference.observation.upper.UpperBound.from_bits word ⦃ returned =>
      match returned with
      | .Ok bound => Word.Admitted word ∧ bound.bits = unsigned word ∧
          FiniteWord bound.bits ∧ Word.magnitude bound.bits = Word.magnitude word
      | .Err error => error = .InvalidWord ∧ ¬Word.Admitted word ⦄ := by
  obtain ⟨returned, decoded_call, decoded⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← decoder_shared] at decoded_call
  cases returned with
  | Ok magnitude =>
    have shifted : (1#u64 <<< 63#i32 : Result Std.U64) = ok 9223372036854775808#u64 := rfl
    have mask : (~~~9223372036854775808#u64 : Std.U64) = 9223372036854775807#u64 := rfl
    simp only [reference.observation.upper.UpperBound.from_bits, decoded_call, bind_tc_ok,
      shifted, lift, mask, spec_ok]
    exact ⟨decoded.1, rfl, unsigned_finite word decoded.1.1, unsigned_magnitude word⟩
  | Err error =>
    simp only [reference.observation.upper.UpperBound.from_bits, decoded_call, bind_tc_ok, spec_ok]
    refine ⟨trivial, ?_⟩
    intro admitted
    cases error with
    | Nonfinite =>
      have finite := admitted.1
      omega
    | Negative =>
      rcases admitted.2 with sign | ⟨exponent, fraction⟩
      · exact decoded.2.1 sign
      · rcases decoded.2.2 with exponent_ne | fraction_ne
        · exact exponent_ne exponent
        · exact fraction_ne fraction

theorem from_bits_admitted (word : Std.U64) (admitted : Word.Admitted word) :
    reference.observation.upper.UpperBound.from_bits word = ok (.Ok ⟨unsigned word⟩) := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (from_bits_spec word)
  cases returned with
  | Ok bound =>
    have same : bound = ⟨unsigned word⟩ := by cases bound; exact congrArg _ contract.2.1
    simpa only [same] using called
  | Err error => exact False.elim (contract.2 admitted)

theorem from_bits_refused (word : Std.U64) (invalid : ¬Word.Admitted word) :
    reference.observation.upper.UpperBound.from_bits word = ok (.Err .InvalidWord) := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (from_bits_spec word)
  cases returned with
  | Ok bound => exact False.elim (invalid contract.1)
  | Err error => simpa only [contract.1] using called

theorem bits_spec (bound : reference.observation.upper.UpperBound) :
    reference.observation.upper.UpperBound.impl.bits bound = ok bound.bits := rfl

theorem min_spec (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.min a b ⦃ returned =>
      (returned = a ∨ returned = b) ∧ FiniteWord returned.bits ∧
        productUnits returned.bits = min (productUnits a.bits) (productUnits b.bits) ⦄ := by
  by_cases ordered : a.bits.val ≤ b.bits.val
  · have condition : a.bits <= b.bits := by scalar_tac
    simp only [reference.observation.upper.UpperBound.min, if_pos condition, spec_ok]
    refine ⟨Or.inl trivial, finite_a, ?_⟩
    exact (Nat.min_eq_left (Nat.mul_le_mul_right _
      (magnitude_mono a.bits b.bits finite_a finite_b ordered))).symm
  · have condition : ¬a.bits <= b.bits := by scalar_tac
    simp only [reference.observation.upper.UpperBound.min, if_neg condition, spec_ok]
    refine ⟨Or.inr trivial, finite_b, ?_⟩
    exact (Nat.min_eq_right (Nat.mul_le_mul_right _
      (magnitude_mono b.bits a.bits finite_b finite_a (by omega)))).symm

def RoundContract (number : Nat)
    (returned : core.result.Result reference.observation.upper.UpperBound
      reference.observation.upper.BoundError) : Prop :=
  match returned with
  | .Ok bound => LeastUpper number bound.bits
  | .Err error => error = .Overflow ∧ productUnits reference.observation.upper.MAX_FINITE_BITS < number

theorem round_spec (numerator : reference.Register 66#usize) :
    reference.observation.upper.UpperBound.from_product_units numerator ⦃ RoundContract (denote numerator) ⦄ := by
  obtain ⟨returned, called, contract⟩ := from_product_units_spec numerator
  rw [called]
  exact contract

theorem add_spec (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.add a b
      ⦃ RoundContract (productUnits a.bits + productUnits b.bits) ⦄ := by
  obtain ⟨decoded_a, call_a, valid_a, value_a⟩ := magnitude_spec a finite_a
  obtain ⟨decoded_b, call_b, valid_b, value_b⟩ := magnitude_spec b finite_b
  obtain ⟨left, call_left, value_left⟩ := spec_imp_exists (product_spec decoded_a one valid_a one_valid)
  obtain ⟨right, call_right, value_right⟩ := spec_imp_exists (product_spec decoded_b one valid_b one_valid)
  have fits : denote left + denote right < radix ^ 66 := by
    rw [value_left, value_right]
    calc
      _ < 2 ^ 4196 + 2 ^ 4196 := Nat.add_lt_add
        (product_bound decoded_a one valid_a one_valid) (product_bound decoded_b one valid_b one_valid)
      _ = 2 ^ 4197 := by rw [← two_mul, ← pow_succ']
      _ < radix ^ 66 := by
        change 2 ^ 4197 < (2 ^ 64) ^ 66
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
  obtain ⟨sum, call_sum, value_sum⟩ := overflowing_add_exact left right fits
  have number : denote sum = productUnits a.bits + productUnits b.bits := by
    rw [value_sum, value_left, value_right, value_a, value_b, one_magnitude]
    rfl
  simp only [reference.observation.upper.UpperBound.add, call_a, call_b, one_call,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, call_left, call_right, call_sum]
  simpa [number] using round_spec sum

theorem multiply_spec (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.multiply a b
      ⦃ RoundContract (Word.magnitude a.bits * Word.magnitude b.bits) ⦄ := by
  obtain ⟨decoded_a, call_a, valid_a, value_a⟩ := magnitude_spec a finite_a
  obtain ⟨decoded_b, call_b, valid_b, value_b⟩ := magnitude_spec b finite_b
  obtain ⟨product, call_product, value_product⟩ := spec_imp_exists
    (product_spec decoded_a decoded_b valid_a valid_b)
  have number : denote product = Word.magnitude a.bits * Word.magnitude b.bits := by
    rw [value_product, value_a, value_b]
  simp only [reference.observation.upper.UpperBound.multiply, call_a, call_b,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, call_product]
  simpa only [number] using round_spec product

theorem zero_least : LeastUpper 0 0#u64 := by
  refine ⟨by unfold FiniteWord; decide, Nat.zero_le _, ?_⟩
  intro word _ before
  scalar_tac

def differenceUnits (a b : reference.observation.upper.UpperBound) : Nat :=
  (productUnits a.bits - productUnits b.bits) + (productUnits b.bits - productUnits a.bits)

theorem abs_difference_spec (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.abs_difference a b
      ⦃ RoundContract (differenceUnits a b) ⦄ := by
  obtain ⟨decoded_a, call_a, valid_a, value_a⟩ := magnitude_spec a finite_a
  obtain ⟨decoded_b, call_b, valid_b, value_b⟩ := magnitude_spec b finite_b
  obtain ⟨left, call_left, value_left⟩ := spec_imp_exists (product_spec decoded_a one valid_a one_valid)
  obtain ⟨right, call_right, value_right⟩ := spec_imp_exists (product_spec decoded_b one valid_b one_valid)
  have left_number : denote left = productUnits a.bits := by
    rw [value_left, value_a, one_magnitude]
    rfl
  have right_number : denote right = productUnits b.bits := by
    rw [value_right, value_b, one_magnitude]
    rfl
  obtain ⟨order, call_compare, compared⟩ := spec_imp_exists (compare_spec left right)
  change Ordered (denote left) (denote right) order at compared
  have source : reference.observation.upper.UpperBound.abs_difference a b =
      (match order with
      | .lt => do
        let difference ← reference.Register.subtract right left
        reference.observation.upper.UpperBound.from_product_units difference
      | .eq => ok (.Ok reference.observation.upper.UpperBound.ZERO)
      | .gt => do
        let difference ← reference.Register.subtract left right
        reference.observation.upper.UpperBound.from_product_units difference) := by
    simp only [reference.observation.upper.UpperBound.abs_difference, call_a, call_b,
      one_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, call_left, call_right, call_compare]
    cases order <;> rfl
  cases order with
  | lt =>
    obtain ⟨difference, call_difference, difference_value⟩ := spec_imp_exists
      (subtract_exact right left (Nat.le_of_lt compared))
    have number : denote difference = differenceUnits a b := by
      unfold differenceUnits
      rw [left_number, right_number] at compared difference_value
      omega
    simp only [source, call_difference, bind_tc_ok]
    simpa only [number] using round_spec difference
  | eq =>
    change denote left = denote right at compared
    have number : differenceUnits a b = 0 := by
      unfold differenceUnits
      rw [left_number, right_number] at compared
      omega
    simp only [source, spec_ok]
    simpa only [RoundContract, number, reference.observation.upper.UpperBound.ZERO] using zero_least
  | gt =>
    obtain ⟨difference, call_difference, difference_value⟩ := spec_imp_exists
      (subtract_exact left right (Nat.le_of_lt compared))
    have number : denote difference = differenceUnits a b := by
      unfold differenceUnits
      rw [left_number, right_number] at compared difference_value
      omega
    simp only [source, call_difference, bind_tc_ok]
    simpa only [number] using round_spec difference

theorem product_units_bounded (word : Std.U64) (finite : FiniteWord word) :
    productUnits word ≤ productUnits reference.observation.upper.MAX_FINITE_BITS := by
  have bounded : word.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
    rw [reference.observation.upper.MAX_FINITE_BITS]
    exact finite
  exact Nat.mul_le_mul_right _ (magnitude_mono word reference.observation.upper.MAX_FINITE_BITS
    finite UpperBoundSearch.maximum_finite bounded)

theorem abs_difference_success (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.abs_difference a b ⦃ returned =>
      ∃ bound, returned = .Ok bound ∧ LeastUpper (differenceUnits a b) bound.bits ⦄ := by
  apply spec_mono (abs_difference_spec a b finite_a finite_b)
  intro returned contract
  cases returned with
  | Ok bound => exact ⟨bound, rfl, contract⟩
  | Err error =>
    have a_bound := product_units_bounded a.bits finite_a
    have b_bound := product_units_bounded b.bits finite_b
    have outside := contract.2
    unfold differenceUnits at outside
    omega

theorem from_u64_placement (word : Std.U64) :
    ∃ numerator, reference.observation.upper.UpperBound.from_u64 word =
      reference.observation.upper.UpperBound.from_product_units numerator ∧
      denote numerator = word.val * 2 ^ 2148 := by
  have offset : reference.observation.upper.PRODUCT_UNIT_SHIFT % 64#usize = ok 36#usize := by
    rw [reference.observation.upper.PRODUCT_UNIT_SHIFT]
    rfl
  have position : reference.observation.upper.PRODUCT_UNIT_SHIFT / 64#usize = ok 33#usize := by
    rw [reference.observation.upper.PRODUCT_UNIT_SHIFT]
    rfl
  have inverse : 64#usize - 36#usize = ok 28#usize := by
    obtain ⟨result, called, value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := 64#usize) (y := 36#usize) (by scalar_tac))
    have same : result = 28#usize := by scalar_tac
    simpa only [same] using called
  have next : 33#usize + 1#usize = ok 34#usize := by
    obtain ⟨result, called, value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := 33#usize) (y := 1#usize) (by scalar_tac))
    have same : result = 34#usize := by scalar_tac
    simpa only [same] using called
  obtain ⟨low, low_call, low_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec word 36#usize (by decide))
  obtain ⟨high, high_call, high_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_spec word 28#usize (by decide))
  have low_nat : low.val = (word.val * 2 ^ 36) % radix := by
    simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
  have high_nat : high.val = word.val / 2 ^ 28 := by
    simpa [Nat.shiftRight_eq_div_pow] using high_value
  obtain ⟨lower, lower_call, lower_eq⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 66#usize 0#u64) 33#usize low (by decide))
  subst lower
  obtain ⟨upper, upper_call, upper_eq⟩ := spec_imp_exists
    (Array.update_spec ((Array.repeat 66#usize 0#u64).set 33#usize low) 34#usize high (by scalar_tac))
  subst upper
  refine ⟨⟨((Array.repeat 66#usize 0#u64).set 33#usize low).set 34#usize high⟩, ?_, ?_⟩
  · simp only [reference.observation.upper.UpperBound.from_u64, offset, position,
      inverse, next, low_call, high_call, lower_call, upper_call, from_limbs_spec, bind_tc_ok]
  · have assembled := Tolerance.two_limb_value (N := 66#usize) 33#usize 34#usize low high
      (by decide) (by decide) (by decide)
    have split := Word.scaled_limb_split word.val 33 36 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at split
    change value _ 66 = _
    have first : (33#usize).val = 33 := by simp
    have second : (34#usize).val = 34 := by simp
    have count : (66#usize).val = 66 := by simp
    simp only [first, second, count, low_nat, high_nat] at assembled
    exact assembled.trans split

theorem from_u64_spec (word : Std.U64) :
    reference.observation.upper.UpperBound.from_u64 word ⦃ returned =>
      ∃ bound, returned = .Ok bound ∧ LeastUpper (word.val * 2 ^ 2148) bound.bits ⦄ := by
  obtain ⟨numerator, source, number⟩ := from_u64_placement word
  rw [source]
  apply spec_mono (round_spec numerator)
  intro returned contract
  rw [number] at contract
  cases returned with
  | Ok bound => exact ⟨bound, rfl, contract⟩
  | Err error =>
    have bounded : word.val < 2 ^ 64 := word.bv.isLt
    have product_bound : word.val * 2 ^ 2148 < 2 ^ 2212 := by
      calc
        _ < 2 ^ 64 * 2 ^ 2148 := Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
        _ = 2 ^ 2212 := by rw [← pow_add]
    have maximum : 2 ^ 2212 ≤ productUnits reference.observation.upper.MAX_FINITE_BITS := by
      norm_num [productUnits, Word.magnitude, Word.exponent, Word.fraction,
        reference.observation.upper.MAX_FINITE_BITS]
    exact False.elim (Nat.not_lt_of_ge (product_bound.le.trans maximum) contract.2)

theorem contract_overflow_iff
    (operation : Result (core.result.Result reference.observation.upper.UpperBound
      reference.observation.upper.BoundError)) (number : Nat)
    (contract : operation ⦃ RoundContract number ⦄) :
    operation = ok (.Err .Overflow) ↔ productUnits reference.observation.upper.MAX_FINITE_BITS < number := by
  obtain ⟨returned, called, result⟩ := spec_imp_exists contract
  rw [called]
  cases returned with
  | Ok bound =>
    have enclosed := result.2.1.trans (product_units_bounded bound.bits result.1)
    constructor
    · intro impossible
      cases impossible
    · intro overflow
      exact False.elim (Nat.not_lt_of_ge enclosed overflow)
  | Err error =>
    rw [result.1]
    exact ⟨fun _ => result.2, fun _ => rfl⟩

theorem add_overflow_iff (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.add a b = ok (.Err .Overflow) ↔
      productUnits reference.observation.upper.MAX_FINITE_BITS < productUnits a.bits + productUnits b.bits :=
  contract_overflow_iff _ _ (add_spec a b finite_a finite_b)

theorem multiply_overflow_iff (a b : reference.observation.upper.UpperBound)
    (finite_a : FiniteWord a.bits) (finite_b : FiniteWord b.bits) :
    reference.observation.upper.UpperBound.multiply a b = ok (.Err .Overflow) ↔
      productUnits reference.observation.upper.MAX_FINITE_BITS < Word.magnitude a.bits * Word.magnitude b.bits :=
  contract_overflow_iff _ _ (multiply_spec a b finite_a finite_b)

theorem from_u64_from_least (word : Std.U64) (upper : Std.U64)
    (least : LeastUpper (word.val * 2 ^ 2148) upper) :
    reference.observation.upper.UpperBound.from_u64 word = ok (.Ok ⟨upper⟩) := by
  obtain ⟨returned, called, bound, same, returned_least⟩ := spec_imp_exists (from_u64_spec word)
  subst returned
  have same_word := least_unique returned_least least
  cases bound
  simp only at same_word
  subst same_word
  exact called

end Navier.SourceProofs.Arithmetic.UpperBoundWrappers

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.min_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.min_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.add_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.multiply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.multiply_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.abs_difference_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.abs_difference_success

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.from_u64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.from_u64_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.add_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.add_overflow_iff

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundWrappers.multiply_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundWrappers.multiply_overflow_iff
