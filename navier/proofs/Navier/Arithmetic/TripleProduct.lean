import Navier.Arithmetic.TripleCapacity

/-!
Exactness of the actual source three-factor product, in units of `2⁻³²²²`.
Both `mul_word` carries are retained before the full integer is streamed into
99 output limbs. Valid finite magnitudes fit that register without truncation.
This file does not establish signed row accumulation or operator correspondence.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.TripleCapacity

namespace Navier.SourceProofs.Arithmetic.TripleProduct

set_option exponentiation.threshold 8192

/-- The actual output loop writes every digit of the shifted three-limb input,
with an exact modulo interpretation even when the output width is insufficient. -/
theorem product_loop_spec (full : reference.Register 3#usize) (shift : Std.Usize)
    (initial : Array Std.U64 99#usize) :
    reference.triple.product_loop full shift initial 0#usize ⦃ returned =>
      value returned.val 99 = denote full * 2 ^ shift.val % radix ^ 99 ⦄ := by
  unfold reference.triple.product_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 99 - index.val)
    (inv := fun (words, index) => index.val ≤ 99 ∧
      value words.val index.val = denote full * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned => value returned.val 99 = denote full * 2 ^ shift.val % radix ^ 99)
    (body := fun (words, index) => reference.triple.product_loop.body full shift words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 99
    · have admitted : index < 99#usize := by scalar_tac
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec full shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : reference.triple.product_loop.body full shift words index =
          ok (.cont (words.set index limb, next)) := by
        simp [reference.triple.product_loop.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by scalar_tac), arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote full * 2 ^ shift.val)).symm
    · have finished : ¬index < 99#usize := by scalar_tac
      have final_count : index.val = 99 := by omega
      simp only [reference.triple.product_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

/-- Both source multiplications keep their carry word; the output then denotes
the exact triple magnitude modulo the 99-limb capacity. -/
theorem product_mod_spec (first second third : binary64.Nonnegative)
    (first_shift : first.shift.val ≤ 2045) (second_shift : second.shift.val ≤ 2045)
    (third_shift : third.shift.val ≤ 2045) :
    reference.triple.product first second third ⦃ returned =>
      denote returned = tripleMagnitude first second third % radix ^ 99 ⦄ := by
  let source : reference.Register 1#usize := ⟨Array.make 1#usize [first.significand]⟩
  have source_value : denote source = first.significand.val := by
    simp [source, denote, value_succ, value_zero]
    rfl
  obtain ⟨⟨firstLow, firstCarry⟩, firstMultiply, firstExact⟩ := spec_imp_exists
    (mul_word_spec source second.significand)
  obtain ⟨firstDigit, firstRead, firstDigitValue⟩ := spec_imp_exists
    (Array.index_usize_spec firstLow.limbs 0#usize (by scalar_tac))
  have firstLow_value : denote firstLow = firstDigit.val := by
    change value firstLow.limbs.val 1 = firstDigit.val
    simp only [value_succ, value_zero, pow_zero, Nat.mul_one, Nat.zero_add]
    have inside : 0 < firstLow.limbs.val.length := by scalar_tac
    simp only [getElem!_pos firstLow.limbs.val 0 inside]
    exact congrArg UScalar.val firstDigitValue.symm
  let pair : reference.Register 2#usize := ⟨Array.make 2#usize [firstDigit, firstCarry]⟩
  have pair_value : denote pair = first.significand.val * second.significand.val := by
    change denote firstLow + firstCarry.val * radix ^ 1 =
      denote source * second.significand.val at firstExact
    rw [firstLow_value, source_value] at firstExact
    have assembled : denote pair = firstDigit.val + firstCarry.val * radix := by
      simp [pair, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using firstExact)
  obtain ⟨⟨secondLow, secondCarry⟩, secondMultiply, secondExact⟩ := spec_imp_exists
    (mul_word_spec pair third.significand)
  obtain ⟨lowDigit, lowRead, lowDigitValue⟩ := spec_imp_exists
    (Array.index_usize_spec secondLow.limbs 0#usize (by scalar_tac))
  obtain ⟨highDigit, highRead, highDigitValue⟩ := spec_imp_exists
    (Array.index_usize_spec secondLow.limbs 1#usize (by scalar_tac))
  have lowDigitAt : secondLow.limbs.val[0]!.val = lowDigit.val := by
    have inside : 0 < secondLow.limbs.val.length := by scalar_tac
    simp only [getElem!_pos secondLow.limbs.val 0 inside]
    exact congrArg UScalar.val lowDigitValue.symm
  have highDigitAt : secondLow.limbs.val[1]!.val = highDigit.val := by
    have inside : 1 < secondLow.limbs.val.length := by scalar_tac
    simp only [getElem!_pos secondLow.limbs.val 1 inside]
    exact congrArg UScalar.val highDigitValue.symm
  have secondLow_value : denote secondLow = lowDigit.val + highDigit.val * radix := by
    change value secondLow.limbs.val 2 = lowDigit.val + highDigit.val * radix
    simp only [value_succ, value_zero, pow_zero, pow_one, Nat.mul_one, Nat.zero_add,
      lowDigitAt, highDigitAt]
  let full : reference.Register 3#usize :=
    ⟨Array.make 3#usize [lowDigit, highDigit, secondCarry]⟩
  have full_value : denote full =
      first.significand.val * second.significand.val * third.significand.val := by
    change denote secondLow + secondCarry.val * radix ^ 2 =
      denote pair * third.significand.val at secondExact
    rw [secondLow_value, pair_value] at secondExact
    have assembled : denote full =
        lowDigit.val + highDigit.val * radix + secondCarry.val * radix ^ 2 := by
      simp [full, denote, value_succ, value_zero]
      rfl
    exact assembled.trans secondExact
  obtain ⟨pairShift, firstAdded, pairShiftValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := first.shift) (y := second.shift) (by scalar_tac))
  obtain ⟨shift, secondAdded, shiftValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := pairShift) (y := third.shift) (by scalar_tac))
  have shift_count : shift.val = first.shift.val + second.shift.val + third.shift.val := by
    scalar_tac
  obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
    (product_loop_spec full shift (Array.repeat 99#usize 0#u64))
  rw [full_value, shift_count, ← triple_factorization] at arithmetic
  dsimp only [source, pair, full] at firstMultiply secondMultiply filled
  simp! only [reference.triple.product, binary64.Nonnegative.parts, bind_tc_ok, from_limbs_spec,
    firstMultiply, firstRead, secondMultiply, lowRead, highRead, firstAdded, secondAdded,
    filled, spec_ok, denote]
  exact arithmetic

/-- The actual source result is the full exact magnitude product for all valid
finite decoded inputs, including the maximum finite significands and shifts. -/
theorem product_spec (first second third : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (second_valid : MagnitudeValid second)
    (third_valid : MagnitudeValid third) :
    reference.triple.product first second third ⦃ returned =>
      denote returned = tripleMagnitude first second third ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (product_mod_spec first second third first_valid.2 second_valid.2 third_valid.2)
  have fits : tripleMagnitude first second third < radix ^ 99 := by
    have capacity : (2 ^ 6294 : Nat) < radix ^ 99 := by
      simpa only [one_mul] using (row_capacity 1 (by decide)).2
    exact (triple_bound first second third first_valid second_valid third_valid).trans capacity
  rw [Nat.mod_eq_of_lt fits] at arithmetic
  simpa only [called, spec_ok] using arithmetic

/-- Source product correspondence for the original finite binary64 words. -/
theorem decoded_product_spec (firstWord secondWord thirdWord : Std.U64)
    (first second third : binary64.Finite)
    (first_valid : FiniteDecoded firstWord first)
    (second_valid : FiniteDecoded secondWord second)
    (third_valid : FiniteDecoded thirdWord third) :
    reference.triple.product first.magnitude second.magnitude third.magnitude ⦃ returned =>
      denote returned = Word.magnitude firstWord * Word.magnitude secondWord *
        Word.magnitude thirdWord ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (product_spec first.magnitude second.magnitude third.magnitude
      (decoded_valid _ _ first_valid) (decoded_valid _ _ second_valid)
      (decoded_valid _ _ third_valid))
  rw [tripleMagnitude, decoded_magnitude _ _ first_valid,
    decoded_magnitude _ _ second_valid, decoded_magnitude _ _ third_valid] at arithmetic
  simpa only [called, spec_ok] using arithmetic

/-- Two exact ONE factors lift a source linear magnitude onto the triple
lattice without changing its rational value. -/
theorem linear_padding_spec (operand : binary64.Nonnegative) (valid : MagnitudeValid operand) :
    reference.triple.product one one operand ⦃ returned =>
      denote returned = scaledMagnitude operand * 2 ^ 2148 ∧
      (denote returned : ℚ) / 2 ^ 3222 = (scaledMagnitude operand : ℚ) / 2 ^ 1074 ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (product_spec one one operand one_valid one_valid valid)
  have numeral := arithmetic.trans (pad_one_linear operand)
  have lattice : (denote returned : ℚ) / 2 ^ 3222 =
      (scaledMagnitude operand : ℚ) / 2 ^ 1074 := by
    rw [arithmetic]
    exact pad_one_linear_lattice operand
  simpa only [called, spec_ok] using And.intro numeral lattice

/-- One exact ONE factor lifts a source quadratic magnitude onto the triple
lattice without changing its rational value. -/
theorem quadratic_padding_spec (first third : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (third_valid : MagnitudeValid third) :
    reference.triple.product first one third ⦃ returned =>
      denote returned = scaledMagnitude first * scaledMagnitude third * 2 ^ 1074 ∧
      (denote returned : ℚ) / 2 ^ 3222 =
        ((scaledMagnitude first * scaledMagnitude third : Nat) : ℚ) / 2 ^ 2148 ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (product_spec first one third first_valid one_valid third_valid)
  have numeral := arithmetic.trans (pad_one_quadratic first third)
  have lattice : (denote returned : ℚ) / 2 ^ 3222 =
      ((scaledMagnitude first * scaledMagnitude third : Nat) : ℚ) / 2 ^ 2148 := by
    rw [arithmetic]
    exact pad_one_quadratic_lattice first third
  simpa only [called, spec_ok] using And.intro numeral lattice

/-- The existing two-factor source call and its padded triple source call
produce the same rational value on their respective exact lattices. -/
theorem quadratic_product_link (first third : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (third_valid : MagnitudeValid third) :
    ∃ pair : reference.Register 66#usize, ∃ padded : reference.Register 99#usize,
      reference.product.product first third = ok pair ∧
      reference.triple.product first one third = ok padded ∧
      denote padded = denote pair * 2 ^ 1074 ∧
      (denote padded : ℚ) / 2 ^ 3222 = (denote pair : ℚ) / 2 ^ 2148 := by
  obtain ⟨pair, pairCalled, pairValue⟩ := spec_imp_exists
    (DecodedProduct.product_spec first third first_valid third_valid)
  obtain ⟨padded, paddedCalled, paddedValue, lattice⟩ := spec_imp_exists
    (quadratic_padding_spec first third first_valid third_valid)
  rw [← pairValue] at paddedValue lattice
  exact ⟨pair, padded, pairCalled, paddedCalled, paddedValue, lattice⟩

end Navier.SourceProofs.Arithmetic.TripleProduct

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.product_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.product_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.product_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.product_mod_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.product_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.decoded_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.decoded_product_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.linear_padding_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.linear_padding_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.quadratic_padding_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.quadratic_padding_spec

/-- info: 'Navier.SourceProofs.Arithmetic.TripleProduct.quadratic_product_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TripleProduct.quadratic_product_link
