import Navier.Arithmetic.FiniteDecoding
import Navier.Arithmetic.Product
import Navier.Arithmetic.ShiftedLimb

/-! Exact products of decoded finite magnitudes in binary64-product units. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.product
open Navier.SourceProofs.Arithmetic.FiniteDecoding

namespace Navier.SourceProofs.Arithmetic.DecodedProduct

set_option exponentiation.threshold 8192

def scaledMagnitude (value : binary64.Nonnegative) : Nat :=
  value.significand.val * 2 ^ value.shift.val

def MagnitudeValid (value : binary64.Nonnegative) : Prop :=
  value.significand.val < 2 ^ 53 ∧ value.shift.val ≤ 2045

theorem product_loop_spec (left right shift : Std.Usize)
    (added : left + right = ok shift) (full : reference.Register 2#usize)
    (initial : Array Std.U64 66#usize) :
    product_loop left right full initial 0#usize ⦃ returned =>
      value returned.val 66 = denote full * 2 ^ shift.val % radix ^ 66 ⦄ := by
  unfold product_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 66 - index.val)
    (inv := fun (words, index) => index.val ≤ 66 ∧
      value words.val index.val = denote full * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned => value returned.val 66 = denote full * 2 ^ shift.val % radix ^ 66)
    (body := fun (words, index) => product_loop.body left right full words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 66
    · have admitted : index < 66#usize := by scalar_tac
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec full shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : product_loop.body left right full words index =
          ok (.cont (words.set index limb, next)) := by
        simp [product_loop.body, admitted, added, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by scalar_tac), arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote full * 2 ^ shift.val)).symm
    · have finished : ¬index < 66#usize := by scalar_tac
      have final_count : index.val = 66 := by omega
      simp only [product_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

theorem product_mod_spec (left right : binary64.Nonnegative)
    (left_shift : left.shift.val ≤ 2045) (right_shift : right.shift.val ≤ 2045) :
    product left right ⦃ returned =>
      denote returned = scaledMagnitude left * scaledMagnitude right % radix ^ 66 ⦄ := by
  let source : reference.Register 1#usize := ⟨Array.make 1#usize [left.significand]⟩
  have source_value : denote source = left.significand.val := by
    simp [source, denote, value_succ, value_zero]
    rfl
  obtain ⟨⟨low, high⟩, multiplied, exact_product⟩ := spec_imp_exists
    (mul_word_spec source right.significand)
  obtain ⟨digit, read_eq, digit_value⟩ := spec_imp_exists
    (Array.index_usize_spec low.limbs 0#usize (by scalar_tac))
  have low_value : denote low = digit.val := by
    change value low.limbs.val 1 = digit.val
    simp only [value_succ, value_zero, pow_zero, Nat.mul_one, Nat.zero_add]
    have inside : 0 < low.limbs.val.length := by scalar_tac
    simp only [getElem!_pos low.limbs.val 0 inside]
    exact congrArg UScalar.val digit_value.symm
  let full : reference.Register 2#usize := ⟨Array.make 2#usize [digit, high]⟩
  have full_value : denote full = left.significand.val * right.significand.val := by
    change denote low + high.val * radix ^ 1 = denote source * right.significand.val at exact_product
    rw [low_value, source_value] at exact_product
    have assembled : denote full = digit.val + high.val * radix := by
      simp [full, denote, value_succ, value_zero]
      rfl
    exact assembled.trans (by simpa only [pow_one] using exact_product)
  obtain ⟨shift, added, shift_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := left.shift) (y := right.shift) (by scalar_tac))
  have shift_count : shift.val = left.shift.val + right.shift.val := by scalar_tac
  obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
    (product_loop_spec left.shift right.shift shift added full (Array.repeat 66#usize 0#u64))
  rw [full_value, shift_count, pow_add] at arithmetic
  have same : left.significand.val * right.significand.val *
      (2 ^ left.shift.val * 2 ^ right.shift.val) = scaledMagnitude left * scaledMagnitude right := by
    unfold scaledMagnitude
    ring
  rw [same] at arithmetic
  dsimp only [source, full] at multiplied filled
  simp! only [product, binary64.Nonnegative.parts, bind_tc_ok, from_limbs_spec,
    multiplied, read_eq, filled, spec_ok, denote]
  exact arithmetic

theorem magnitude_bound (value : binary64.Nonnegative) (valid : MagnitudeValid value) :
    scaledMagnitude value < 2 ^ 2098 := by
  calc
    _ ≤ value.significand.val * 2 ^ 2045 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) valid.2)
    _ < 2 ^ 53 * 2 ^ 2045 := Nat.mul_lt_mul_of_pos_right valid.1 (by positivity)
    _ = 2 ^ 2098 := by rw [← pow_add]

theorem product_bound (left right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (right_valid : MagnitudeValid right) :
    scaledMagnitude left * scaledMagnitude right < 2 ^ 4196 := by
  calc
    _ ≤ scaledMagnitude left * 2 ^ 2098 := Nat.mul_le_mul_left _ (Nat.le_of_lt (magnitude_bound right right_valid))
    _ < 2 ^ 2098 * 2 ^ 2098 := Nat.mul_lt_mul_of_pos_right (magnitude_bound left left_valid) (by positivity)
    _ = 2 ^ 4196 := by rw [← pow_add]

theorem product_spec (left right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (right_valid : MagnitudeValid right) :
    product left right ⦃ returned => denote returned = scaledMagnitude left * scaledMagnitude right ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := spec_imp_exists (product_mod_spec left right left_valid.2 right_valid.2)
  have fits : scaledMagnitude left * scaledMagnitude right < radix ^ 66 := by
    refine (product_bound left right left_valid right_valid).trans_le ?_
    change 2 ^ 4196 ≤ (2 ^ 64) ^ 66
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  rw [Nat.mod_eq_of_lt fits] at arithmetic
  simpa only [called, spec_ok] using arithmetic

theorem decoded_magnitude (word : Std.U64) (decoded : binary64.Finite)
    (admitted : FiniteDecoded word decoded) :
    scaledMagnitude decoded.magnitude = Word.magnitude word := by
  exact admitted.1.2.1.trans (unsigned_magnitude word)

theorem decoded_valid (word : Std.U64) (decoded : binary64.Finite)
    (admitted : FiniteDecoded word decoded) : MagnitudeValid decoded.magnitude :=
  admitted.1.2.2

def one : binary64.Nonnegative := ⟨4503599627370496#u64, 1022#usize⟩

theorem one_call : binary64.Nonnegative.ONE = ok one := by
  unfold binary64.Nonnegative.ONE
  rfl

theorem one_valid : MagnitudeValid one := by constructor <;> decide

theorem one_magnitude : scaledMagnitude one = 2 ^ 1074 := by
  change (2 : Nat) ^ 52 * 2 ^ 1022 = 2 ^ 1074
  rw [← pow_add]

end Navier.SourceProofs.Arithmetic.DecodedProduct
/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.scaledMagnitude' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.scaledMagnitude

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.MagnitudeValid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.MagnitudeValid

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.product_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.product_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.product_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.product_mod_spec

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.magnitude_bound

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.product_bound

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.product_spec


/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.decoded_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.decoded_magnitude

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.decoded_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.decoded_valid

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.one

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.one_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.one_call

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.one_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.one_valid

/-- info: 'Navier.SourceProofs.Arithmetic.DecodedProduct.one_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.DecodedProduct.one_magnitude
