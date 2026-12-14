import Navier.Arithmetic.ProbeEvaluation
import Navier.Arithmetic.ProbeRadius

/-! Stored-word regressions derived from the actual fixed-probe source contracts.
Zero readout assertions are conditional on Rust success; the rejection theorems
exclude forged successful records without asserting a complete success witness. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundWrappers
open Navier.SourceProofs.Handoff.Rounding
open Navier.SourceProofs.Arithmetic.ProbeEvaluation
open Navier.SourceProofs.Arithmetic.ProbeRadius
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding
open Navier.Semantics.NearestRounding
open reference.observation.probe reference.observation.upper

namespace Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions

set_option exponentiation.threshold 16384

/-- The largest supported zero field. -/
def zeroField : Slice Std.U64 := (Array.repeat 64#usize 0#u64).to_slice

/-- A four-cell stored pulse, with all other cells zero. -/
def pulse (amplitude : Std.U64) : Slice Std.U64 :=
  (Array.make 4#usize [amplitude, 0#u64, 0#u64, 0#u64]).to_slice

def zeroPulse : Slice Std.U64 := pulse 0#u64

def positivePulse : Slice Std.U64 := pulse 0x3ff0000000000000#u64

private theorem zero_word : Word.magnitude 0#u64 = 0 := by
  norm_num [Word.magnitude, Word.exponent, Word.fraction]

private theorem rounded_positive_zero : Rounded .binary64 false 0 0 := by
  refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
  simp only [normalFloor, minimumShift, Format.fractionBits, Format.maxScale,
    Nat.reduceAdd, gt_iff_lt, Nat.reduceLT, ↓reduceIte]
  refine ⟨0, ?_, ?_⟩
  · simp [NearestEven, Nat.dist]
  · norm_num [bits, magnitudeBits, scale, normalFloor, minimumShift, Format.fractionBits]

private theorem multiplication_zero (weight product : Std.U64) (finite : FiniteWord weight)
    (actual : Navier.Semantics.FiniteMultiplication.Product weight.val 0 product.val) :
    product = 0#u64 := by
  have decoded := decoded_word weight (finite_admitted weight finite).1
  have decoded_zero := decoded_word 0#u64 (by norm_num [Word.exponent])
  have rounded := Navier.Semantics.FiniteMultiplication.rounded actual decoded decoded_zero
  have sign : negativeBit .binary64 weight.val = false := by
    have positive_sign : weight.val / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by unfold FiniteWord at finite; omega)
    change decide (weight.val / 2 ^ 63 ≠ 0) = false
    rw [positive_sign]
    rfl
  rw [zero_word, Nat.mul_zero, sign] at rounded
  have zero_sign : negativeBit .binary64 0 = false := rfl
  rw [zero_sign] at rounded
  change Rounded .binary64 false 0 product.val at rounded
  apply UScalar.eq_of_val_eq
  exact rounded_unique rounded rounded_positive_zero

private theorem addition_zero (scalar : Std.U64)
    (actual : Navier.Semantics.FiniteAddition.Evaluates .add 0 0 scalar.val) :
    scalar = 0#u64 := by
  have decoded_zero := decoded_word 0#u64 (by norm_num [Word.exponent])
  have rounded := Navier.Semantics.FiniteAddition.rounded actual decoded_zero decoded_zero
  have rounded' : Rounded .binary64 false 0 scalar.val := by
    simpa [Navier.Semantics.FiniteAddition.RoundedSum, Navier.Semantics.FiniteAddition.exactSum,
      Navier.Semantics.FiniteAddition.signed, Navier.Semantics.FiniteAddition.resultNegative,
      Navier.Semantics.FiniteAddition.rightNegative, negativeBit, Format.signBit, zero_word] using rounded
  apply UScalar.eq_of_val_eq
  exact rounded_unique rounded' rounded_positive_zero

private theorem rounded_zero_prefix (field : Slice Std.U64) (coefficients : Coefficients)
    (count : Nat) (scalar : Std.U64)
    (zeros : ∀ cell < count, field.val[cell]! = 0#u64)
    (finite : ∀ cell < count, FiniteWord coefficients.val[cell]!)
    (rounded : RoundedPrefix field coefficients count scalar) : scalar = 0#u64 := by
  induction count generalizing scalar with
  | zero => exact rounded
  | succ count ih =>
    obtain ⟨previous, product, prior, multiplication, addition⟩ := rounded
    have previous_zero := ih previous (fun cell inside => zeros cell (by omega))
      (fun cell inside => finite cell (by omega)) prior
    have field_zero := zeros count (by omega)
    rw [field_zero] at multiplication
    have product_zero := multiplication_zero coefficients.val[count]! product
      (finite count (by omega)) multiplication
    rw [previous_zero, product_zero] at addition
    exact addition_zero scalar addition

private theorem zero_success (field : Slice Std.U64) (reading : Evaluation)
    (actual : evaluate field = ok (.Ok reading))
    (zeros : ∀ cell < field.val.length, field.val[cell]! = 0#u64) :
    reading.value = 0#u64 ∧ denote reading.evaluation = 0 := by
  have account := successful_account field reading actual
  have finite : ∀ cell < field.val.length, FiniteWord reading.coefficients.val[cell]! := by
    intro cell inside
    have bound : cell < 64 := inside.trans_le account.dimension.2
    let index : Std.Usize := UScalar.ofNatCore cell (by scalar_tac)
    have index_value : index.val = cell := by rfl
    obtain ⟨_, weight, error, _, stored, finite, _⟩ := account.coefficients index (by simpa only [index_value] using inside)
    simpa only [stored, index_value] using finite
  have scalar_zero := rounded_zero_prefix field reading.coefficients field.val.length reading.value
    zeros finite account.rounded
  have exact_zero : prefixExact field reading.coefficients field.val.length = 0 := by
    unfold prefixExact
    apply Finset.sum_eq_zero
    intro cell member
    rw [zeros cell (Finset.mem_range.mp member)]
    simp [signedWord, zero_word]
  refine ⟨scalar_zero, ?_⟩
  rw [account.evaluation, exact_zero, scalar_zero]
  simp [signedWord, zero_word]

/-- Every successful actual zero-field call has positive zero and zero discrepancy. -/
theorem zero_field_success_is_zero (reading : Evaluation)
    (actual : evaluate zeroField = ok (.Ok reading)) :
    reading.value = 0#u64 ∧ denote reading.evaluation = 0 := by
  apply zero_success zeroField reading actual
  intro cell inside
  change cell < 64 at inside
  change (List.replicate 64 0#u64)[cell]! = 0#u64
  exact List.getElem!_replicate 0#u64 inside

/-- A zero-amplitude pulse has the same exact successful readout property. -/
theorem zero_pulse_success_is_zero (reading : Evaluation)
    (actual : evaluate zeroPulse = ok (.Ok reading)) :
    reading.value = 0#u64 ∧ denote reading.evaluation = 0 := by
  apply zero_success zeroPulse reading actual
  intro cell inside
  change cell < 4 at inside
  change (List.replicate 4 0#u64)[cell]! = 0#u64
  exact List.getElem!_replicate 0#u64 inside

/-- A wrong nonzero scalar cannot be the actual successful zero-field result. -/
theorem zero_field_rejects_nonzero_scalar (reading : Evaluation) (wrong : reading.value ≠ 0#u64) :
    evaluate zeroField ≠ ok (.Ok reading) := by
  intro actual
  exact wrong (zero_field_success_is_zero reading actual).1

theorem zero_pulse_rejects_nonzero_scalar (reading : Evaluation) (wrong : reading.value ≠ 0#u64) :
    evaluate zeroPulse ≠ ok (.Ok reading) := by
  intro actual
  exact wrong (zero_pulse_success_is_zero reading actual).1

/-- At the positive tent seam, replacing the stored coefficient by zero is rejected. -/
theorem positive_tent_cell_rejects_zero_coefficient (reading : Evaluation)
    (wrong : reading.coefficients.val[0]! = 0#u64) :
    evaluate positivePulse ≠ ok (.Ok reading) := by
  intro actual
  have account := successful_account positivePulse reading actual
  have enclosure := Account.coefficient_enclosure positivePulse reading account 0#usize (by decide)
  have lower := enclosure.2.2.1
  change TentCoefficient.numerator 4 0 * 2 ^ 1074 ≤ 32 * Word.magnitude reading.coefficients.val[0]! at lower
  rw [wrong, zero_word, Nat.mul_zero] at lower
  have numerator : TentCoefficient.numerator 4 0 = 24 := by rfl
  rw [numerator] at lower
  exact (Nat.not_le_of_gt (Nat.mul_pos (by decide : 0 < 24) (Nat.two_pow_pos 1074))) lower

private theorem register_injective {N : Std.Usize} (left right : reference.Register N)
    (same : denote left = denote right) : left = right := by
  have words : left.limbs.val = right.limbs.val := by
    apply List.ext_getElem
    · exact left.limbs.property.trans right.limbs.property.symm
    · intro cell left_inside right_inside
      apply UScalar.eq_of_val_eq
      have inside : cell < N.val := by simpa only [left.limbs.property] using left_inside
      have digit := congrArg (fun number => number / radix ^ cell % radix) same
      simp only [denote, value_digit, if_pos inside] at digit
      simpa only [getElem!_pos left.limbs.val cell left_inside,
        getElem!_pos right.limbs.val cell right_inside] using digit
  cases left
  cases right
  congr 1
  exact Subtype.ext words

/-- Zero addition returns the identical working register, not just an equal magnitude. -/
theorem zero_radius_addition (radius : reference.Register 132#usize) :
    add_radius radius UpperBound.ZERO = ok (.Ok (), radius) := by
  obtain ⟨next, actual, same⟩ := zero_radius_input radius
  rw [register_injective next radius same] at actual
  exact actual

/-- The raw negative-zero radius is admitted and also leaves every limb unchanged. -/
theorem negative_zero_radius_addition (radius : reference.Register 132#usize) :
    add_radius radius ⟨0x8000000000000000#u64⟩ = ok (.Ok (), radius) := by
  let zero : UpperBound := ⟨0x8000000000000000#u64⟩
  have admitted : Word.Admitted zero.bits := by
    dsimp only [zero]
    unfold Word.Admitted Word.exponent Word.fraction
    decide
  have magnitude : contribution zero = 0 := by
    dsimp only [zero]
    norm_num [contribution, Word.magnitude, Word.exponent, Word.fraction]
  obtain ⟨⟨status, next⟩, actual, wrapped, outcome⟩ := spec_imp_exists (add_radius_admitted_spec radius zero admitted)
  dsimp only at wrapped outcome
  have bounded : denote radius < radix ^ 132 := denote_bound radius
  rw [magnitude, Nat.add_zero, Nat.mod_eq_of_lt bounded] at wrapped
  rw [magnitude, Nat.add_zero, if_pos bounded] at outcome
  rw [outcome, register_injective next radius wrapped] at actual
  exact actual

/-- The maximal 132-limb working radius. -/
def fullRadius : reference.Register 132#usize :=
  ⟨Array.repeat 132#usize 18446744073709551615#u64⟩

private theorem maximal_digits (words : List Std.U64) (count : Nat)
    (full : ∀ cell < count, words[cell]!.val = radix - 1) :
    value words count + 1 = radix ^ count := by
  induction count with
  | zero => simp [value_zero]
  | succ count ih =>
    have prior := ih (fun cell inside => full cell (by omega))
    rw [value_succ, full count (by omega), pow_succ]
    have radix_positive : 0 < radix := by decide
    have predecessor : radix - 1 + 1 = radix := by omega
    nlinarith only [prior, predecessor]

private theorem full_radius_capacity : denote fullRadius + 1 = radix ^ 132 := by
  apply maximal_digits
  intro cell inside
  change cell < 132 at inside
  change (List.replicate 132 18446744073709551615#u64)[cell]!.val = radix - 1
  rw [List.getElem!_replicate 18446744073709551615#u64 inside]
  decide

private theorem wrap_from_maximum (capacity original amount : Nat)
    (maximum : original + 1 = capacity) (positive : 0 < amount) (small : amount < capacity) :
    capacity ≤ original + amount ∧ (original + amount) % capacity = amount - 1 ∧
      amount - 1 < original := by
  have split : original + amount = amount - 1 + capacity := by omega
  have remainder : amount - 1 < capacity := by omega
  refine ⟨by omega, ?_, by omega⟩
  rw [split, Nat.add_mod_right, Nat.mod_eq_of_lt remainder]

private theorem maximum_radius_overflow (radius : reference.Register 132#usize) (charge : UpperBound)
    (finite : FiniteWord charge.bits) (maximum : denote radius + 1 = radix ^ 132)
    (positive : 0 < contribution charge) (small : contribution charge < radix ^ 132) :
    ∃ next, add_radius radius charge = ok (.Err .Overflow, next) ∧
      denote next = contribution charge - 1 ∧ next ≠ radius := by
  have arithmetic := wrap_from_maximum (radix ^ 132) (denote radius) (contribution charge)
    maximum positive small
  obtain ⟨next, actual, wrapped⟩ := add_radius_overflow radius charge finite arithmetic.1
  have value_wrapped := wrapped.trans arithmetic.2.1
  refine ⟨next, actual, value_wrapped, ?_⟩
  intro same
  have equal_value := congrArg denote same
  rw [value_wrapped] at equal_value
  exact (Nat.ne_of_lt arithmetic.2.2) equal_value

/-- Overflow mutates the full register to the wrapped value of a minimum subnormal charge. -/
theorem overflowing_radius_wraps :
    ∃ next, add_radius fullRadius ⟨1#u64⟩ = ok (.Err .Overflow, next) ∧
      denote next = 2 ^ 3223 - 1 ∧ next ≠ fullRadius := by
  have finite : FiniteWord (1#u64) := by unfold FiniteWord; decide
  have amount : contribution (⟨1#u64⟩ : UpperBound) = 2 ^ 3223 := by
    norm_num [contribution, Word.magnitude, Word.exponent, Word.fraction]
  have positive : 0 < contribution (⟨1#u64⟩ : UpperBound) := by
    rw [amount]
    exact Nat.two_pow_pos 3223
  have small : contribution (⟨1#u64⟩ : UpperBound) < radix ^ 132 := by
    rw [amount]
    change 2 ^ 3223 < (2 ^ 64) ^ 132
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have wrapped := maximum_radius_overflow fullRadius ⟨1#u64⟩ finite full_radius_capacity positive small
  simpa only [amount] using wrapped

/-- Negative finite input is an ordinary Rust refusal and retains the input radius. -/
theorem negative_radius_refused (radius : reference.Register 132#usize) :
    add_radius radius ⟨0xbff0000000000000#u64⟩ = ok (.Err .InvalidWord, radius) :=
  negative_one_refusal radius

/-- Positive infinity is refused inside outer Aeneas success, with the input retained. -/
theorem infinite_radius_refused (radius : reference.Register 132#usize) :
    add_radius radius ⟨0x7ff0000000000000#u64⟩ = ok (.Err .InvalidWord, radius) :=
  add_radius_invalid_word radius _ (by unfold Word.Admitted Word.exponent Word.fraction; decide)

theorem nan_radius_refused (radius : reference.Register 132#usize) :
    add_radius radius ⟨0x7ff8000000000000#u64⟩ = ok (.Err .InvalidWord, radius) :=
  add_radius_invalid_word radius _ (by unfold Word.Admitted Word.exponent Word.fraction; decide)

end Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_field_success_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_field_success_is_zero

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_pulse_success_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_pulse_success_is_zero

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_field_rejects_nonzero_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_field_rejects_nonzero_scalar

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_pulse_rejects_nonzero_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_pulse_rejects_nonzero_scalar

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.positive_tent_cell_rejects_zero_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.positive_tent_cell_rejects_zero_coefficient

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_radius_addition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.zero_radius_addition

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.negative_zero_radius_addition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.negative_zero_radius_addition

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.overflowing_radius_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.overflowing_radius_wraps

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.negative_radius_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.negative_radius_refused

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.infinite_radius_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.infinite_radius_refused

/-- info: 'Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.nan_radius_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProbeReadoutRegressions.nan_radius_refused
