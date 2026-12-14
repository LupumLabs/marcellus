import Navier.Arithmetic.DecodedProduct
import Navier.Arithmetic.ProductRounding
import Navier.Arithmetic.UpwardRounding

/-! Least finite enclosures returned by the integer-only observation helper. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding reference.observation.upper
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Encoding
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.ProductRounding
open Navier.SourceProofs.Handoff.Rounding
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.SourceProofs.Arithmetic.UpwardRounding

namespace Navier.SourceProofs.Arithmetic.UpperBound

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def productUnits (word : Std.U64) : Nat := Word.magnitude word * 2 ^ 1074

def LeastUpper (number : Nat) (word : Std.U64) : Prop :=
  FiniteWord word ∧ number ≤ productUnits word ∧
    ∀ other, FiniteWord other → other.val < word.val → productUnits other < number

theorem magnitude_spec (bound : reference.observation.upper.UpperBound) (valid : FiniteWord bound.bits) :
    ∃ magnitude, reference.observation.upper.UpperBound.magnitude bound = ok (.Ok magnitude) ∧
      MagnitudeValid magnitude ∧ scaledMagnitude magnitude = Word.magnitude bound.bits := by
  obtain ⟨returned, decoded_call, decoded_spec⟩ := spec_imp_exists (Word.from_bits_spec bound.bits)
  rw [← decoder_shared] at decoded_call
  cases returned with
  | Err error =>
    have admitted := finite_admitted bound.bits valid
    cases error with
    | Nonfinite =>
      have finite_exponent := admitted.1
      omega
    | Negative =>
      have sign_zero : bound.bits.val / 2 ^ 63 = 0 := by
        apply Nat.div_eq_of_lt
        unfold FiniteWord at valid
        omega
      exact False.elim (decoded_spec.2.1 sign_zero)
  | Ok magnitude =>
    refine ⟨magnitude, ?_, decoded_spec.2.2, decoded_spec.2.1⟩
    simp only [reference.observation.upper.UpperBound.magnitude, decoded_call, bind_tc_ok]

private theorem finite_of_range (word : Std.U64) (range : word.val ≤ 9218868437227405312)
    (exponent : Word.exponent word < 2047) : FiniteWord word := by
  have quotient : word.val / 2 ^ 52 < 2 ^ 11 := by omega
  have bounded : word.val / 2 ^ 52 < 2047 := by
    simpa only [Word.exponent, Nat.mod_eq_of_lt quotient] using exponent
  have bound := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp bounded
  unfold FiniteWord
  omega

private theorem infinity_of_range (word : Std.U64) (range : word.val ≤ 9218868437227405312)
    (exponent : Word.exponent word = 2047) : word.val = 9218868437227405312 := by
  have quotient : word.val / 2 ^ 52 < 2 ^ 11 := by omega
  have exact_quotient : word.val / 2 ^ 52 = 2047 := by
    simpa only [Word.exponent, Nat.mod_eq_of_lt quotient] using exponent
  omega

theorem from_product_units_spec (numerator : reference.Register 66#usize) :
    ∃ returned, reference.observation.upper.UpperBound.from_product_units numerator = ok returned ∧
      match returned with
      | .Ok bound => LeastUpper (denote numerator) bound.bits
      | .Err error => error = .Overflow ∧
          productUnits reference.observation.upper.MAX_FINITE_BITS < denote numerator := by
  obtain ⟨encoded, encoded_call, _, encoded_rounded⟩ :=
    round_product_units_spec .Binary64 .Positive numerator
  obtain ⟨word, word_call, word_value⟩ := word_to_bits_spec encoded
  have rounded : Rounded .binary64 false (denote numerator) word.val := by
    simpa only [format, negative, ← word_value] using encoded_rounded
  have range : word.val ≤ 9218868437227405312 := positive_rounded_range rounded
  obtain ⟨decoded, decoded_call, decoded_spec⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases decoded with
  | none =>
    have infinity := infinity_of_range word range decoded_spec
    refine ⟨.Err .Overflow, ?_, rfl, ?_⟩
    · simp only [reference.observation.upper.UpperBound.from_product_units,
        encoded_call, bind_tc_ok, word_call, decoded_call]
    · simpa only [productUnits, reference.observation.upper.MAX_FINITE_BITS] using
        overflow_above_max rounded infinity
  | some decoded =>
    have finite : FiniteWord word := finite_of_range word range (by
      simpa only [unsigned_exponent] using decoded_spec.1.1.1)
    obtain ⟨represented, represented_call, represented_spec⟩ := spec_imp_exists
      (product_spec decoded.magnitude one (decoded_valid word decoded decoded_spec) one_valid)
    have represented_value : denote represented = productUnits word := by
      rw [represented_spec, decoded_magnitude word decoded decoded_spec, one_magnitude]
      rfl
    obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec represented numerator)
    change Ordered (denote represented) (denote numerator) order at compared
    rw [represented_value] at compared
    have source : reference.observation.upper.UpperBound.from_product_units numerator =
        (do
          let flag ← match order with | .lt => ok true | .eq => ok false | .gt => ok false
          if flag then
            if word = reference.observation.upper.MAX_FINITE_BITS then
              ok (.Err .Overflow)
            else do
              let next ← word + 1#u64
              ok (.Ok ⟨next⟩)
          else ok (.Ok ⟨word⟩)) := by
      simp only [reference.observation.upper.UpperBound.from_product_units,
        encoded_call, bind_tc_ok, word_call, decoded_call,
        binary64.Finite.impl.magnitude, one_call, represented_call, compare_call]
      rfl
    cases order with
    | lt =>
      change productUnits word < denote numerator at compared
      by_cases maximum : word = reference.observation.upper.MAX_FINITE_BITS
      · refine ⟨.Err .Overflow, ?_, rfl, ?_⟩
        · simp only [source, bind_tc_ok, maximum, ↓reduceIte]
        · simpa only [maximum] using compared
      · have not_maximum : word.val ≠ 9218868437227405311 := by
          intro same
          apply maximum
          apply UScalar.eq_of_val_eq
          rw [reference.observation.upper.MAX_FINITE_BITS]
          scalar_tac
        obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
          (Std.U64.add_spec (x := word) (y := 1#u64) (by
            unfold FiniteWord at finite
            scalar_tac))
        have successor : next.val = word.val + 1 := by scalar_tac
        have next_finite : FiniteWord next := by unfold FiniteWord at *; omega
        refine ⟨.Ok ⟨next⟩, ?_, next_finite, ?_⟩
        · simp only [source, bind_tc_ok, if_neg maximum, next_call, ↓reduceIte]
        · exact advanced_least rounded finite next_finite successor compared
    | eq =>
      change productUnits word = denote numerator at compared
      refine ⟨.Ok ⟨word⟩, by simp only [source, bind_tc_ok, Bool.false_eq_true, ↓reduceIte], finite, ?_⟩
      exact retained_least rounded finite (Nat.le_of_eq compared.symm)
    | gt =>
      change denote numerator < productUnits word at compared
      refine ⟨.Ok ⟨word⟩, by simp only [source, bind_tc_ok, Bool.false_eq_true, ↓reduceIte], finite, ?_⟩
      exact retained_least rounded finite (Nat.le_of_lt compared)

theorem returned_least (numerator : reference.Register 66#usize)
    (bound : reference.observation.upper.UpperBound)
    (actual : reference.observation.upper.UpperBound.from_product_units numerator = ok (.Ok bound)) :
    LeastUpper (denote numerator) bound.bits := by
  obtain ⟨returned, called, specification⟩ := from_product_units_spec numerator
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at specification
  exact specification

theorem least_unique {number : Nat} {left right : Std.U64}
    (a : LeastUpper number left) (b : LeastUpper number right) : left = right := by
  have left_encloses := a.2.1
  have right_encloses := b.2.1
  have values : left.val = right.val := by
    by_contra different
    rcases Nat.lt_or_gt_of_ne different with before | after
    · have failed := b.2.2 left a.1 before
      omega
    · have failed := a.2.2 right b.1 after
      omega
  exact UScalar.eq_of_val_eq values

theorem overflow_iff (numerator : reference.Register 66#usize) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Err .Overflow) ↔
      productUnits reference.observation.upper.MAX_FINITE_BITS < denote numerator := by
  obtain ⟨returned, called, specification⟩ := from_product_units_spec numerator
  constructor
  · intro actual
    have same := Result.ok.inj (called.symm.trans actual)
    rw [same] at specification
    exact specification.2
  · intro outside
    cases returned with
    | Err error =>
      rw [specification.1] at called
      exact called
    | Ok bound =>
      have maximum_finite : FiniteWord reference.observation.upper.MAX_FINITE_BITS := by
        simp only [FiniteWord, reference.observation.upper.MAX_FINITE_BITS]
        decide
      have order : bound.bits.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
        rw [reference.observation.upper.MAX_FINITE_BITS]
        exact specification.1
      have upper := Nat.mul_le_mul_right (2 ^ 1074)
        (magnitude_mono bound.bits reference.observation.upper.MAX_FINITE_BITS
          specification.1 maximum_finite order)
      change productUnits bound.bits ≤ productUnits reference.observation.upper.MAX_FINITE_BITS at upper
      have enclosed := specification.2.1
      omega

theorem from_least (numerator : reference.Register 66#usize) (word : Std.U64)
    (least : LeastUpper (denote numerator) word) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Ok ⟨word⟩) := by
  obtain ⟨returned, called, specification⟩ := from_product_units_spec numerator
  cases returned with
  | Err error =>
    have maximum_finite : FiniteWord reference.observation.upper.MAX_FINITE_BITS := by
      simp only [FiniteWord, reference.observation.upper.MAX_FINITE_BITS]
      decide
    have order : word.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
      rw [reference.observation.upper.MAX_FINITE_BITS]
      exact least.1
    have upper := Nat.mul_le_mul_right (2 ^ 1074)
      (magnitude_mono word reference.observation.upper.MAX_FINITE_BITS
        least.1 maximum_finite order)
    change productUnits word ≤ productUnits reference.observation.upper.MAX_FINITE_BITS at upper
    have enclosed := least.2.1
    have outside := specification.2
    omega
  | Ok bound =>
    have same := least_unique specification least
    have bound_same : bound = ⟨word⟩ := by
      cases bound
      exact congrArg reference.observation.upper.UpperBound.mk same
    rw [bound_same] at called
    exact called

theorem exact_product_units (numerator : reference.Register 66#usize) (word : Std.U64)
    (finite : FiniteWord word) (exact_value : denote numerator = productUnits word) :
    reference.observation.upper.UpperBound.from_product_units numerator = ok (.Ok ⟨word⟩) := by
  apply from_least numerator word
  refine ⟨finite, Nat.le_of_eq exact_value, ?_⟩
  intro other other_finite before
  rw [exact_value]
  exact Nat.mul_lt_mul_of_pos_right
    (magnitude_strict_mono other word other_finite finite before) (Nat.two_pow_pos _)

end Navier.SourceProofs.Arithmetic.UpperBound

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.from_product_units_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.from_product_units_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.magnitude_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.returned_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.returned_least

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.least_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.least_unique

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.overflow_iff

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.from_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.from_least

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBound.exact_product_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBound.exact_product_units
