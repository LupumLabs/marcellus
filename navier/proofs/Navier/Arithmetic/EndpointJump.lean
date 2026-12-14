import Navier.Arithmetic.Signed

/-! Exact endpoint displacement on the stored-word product lattice. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open reference.transport.periodic.audit.affine.time.endpoint

namespace Navier.SourceProofs.Arithmetic.EndpointJump

set_option exponentiation.threshold 8192

theorem cell_size_bound : 3 * 2 ^ 4196 < 2 ^ 4198 := by
  calc
    _ < 2 ^ 2 * 2 ^ 4196 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem cell_capacity (count : Nat) (within : count ≤ 3) : count * 2 ^ 4196 < radix ^ 66 := by
  apply ((Nat.mul_le_mul_right _ within).trans_lt cell_size_bound).trans_le
  change 2 ^ 4198 ≤ (2 ^ 64) ^ 66
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

def cellValue (source derivative candidate : binary64.Finite) (duration : binary64.Nonnegative) : Int :=
  (2 ^ 1074 : Int) * (scaledFinite candidate - scaledFinite source) -
    (scaledMagnitude duration : Int) * scaledFinite derivative

theorem cell_spec (source derivative candidate : binary64.Finite) (duration : binary64.Nonnegative)
    (source_valid : MagnitudeValid source.magnitude) (derivative_valid : MagnitudeValid derivative.magnitude)
    (candidate_valid : MagnitudeValid candidate.magnitude) (duration_valid : MagnitudeValid duration) :
    ∃ numerator, cell_jump source derivative candidate duration = ok (.Ok numerator) ∧
      denote numerator = (cellValue source derivative candidate duration).natAbs ∧
      denote numerator < 2 ^ 4198 := by
  obtain ⟨sum1, call1, size1, value1⟩ := product_bounded emptySum 0
    (by rw [empty_sum_size]; exact Nat.le_refl _) one candidate false one_valid candidate_valid
    (cell_capacity 1 (by decide))
  obtain ⟨sum2, call2, size2, value2⟩ := product_bounded sum1 1 size1 one source true one_valid source_valid
    (cell_capacity 2 (by decide))
  obtain ⟨sum3, call3, size3, value3⟩ := product_bounded sum2 2 size2 duration derivative true
    duration_valid derivative_valid (cell_capacity 3 (by decide))
  obtain ⟨numerator, magnitude_call, magnitude⟩ := spec_imp_exists (signed_magnitude_spec sum3)
  have exact_sum : sumValue sum3 = cellValue source derivative candidate duration := by
    rw [value3, value2, value1]
    simp only [empty_sum_value, Bool.false_eq_true, ↓reduceIte, zero_add,
      one_magnitude, Nat.cast_pow, Nat.cast_ofNat, cellValue]
    ring
  refine ⟨numerator, ?_, magnitude.trans (congrArg Int.natAbs exact_sum), ?_⟩
  · dsimp only [emptySum] at call1
    simp! only [cell_jump, one_call, bind_tc_ok, call1, core.result.Result.Insts.CoreOpsTry.branch,
      call2, call3, magnitude_call]
  · rw [magnitude]
    exact (signed_magnitude_bound sum3).trans_lt (size3.trans_lt cell_size_bound)

theorem finite_spec (word : Std.U64) (field : EndpointField) (cell : Std.Usize) :
    finite word field cell ⦃ returned => match returned with
      | .Ok decoded => FiniteDecoded word decoded
      | .Err error => Word.exponent word = 2047 ∧ error = .Nonfinite field cell ⦄ := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result <;> simp only [finite, called, bind_tc_ok, spec_ok]
  · exact ⟨specification, trivial⟩
  · exact specification

theorem finite_admitted (word : Std.U64) (field : EndpointField) (cell : Std.Usize)
    (admitted : Word.exponent word < 2047) :
    ∃ decoded, finite word field cell = ok (.Ok decoded) ∧ FiniteDecoded word decoded := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (finite_spec word field cell)
  cases result with
  | Ok decoded => exact ⟨decoded, called, checked⟩
  | Err _ => have := checked.1; omega

def wordCellValue (source derivative candidate : Slice Std.U64) (duration : Std.U64) (cell : Nat) : Int :=
  (2 ^ 1074 : Int) * (signedWord candidate.val[cell]! - signedWord source.val[cell]!) -
    (Word.magnitude duration : Int) * signedWord derivative.val[cell]!

def partialNumerator (source derivative candidate : Slice Std.U64) (duration : Std.U64) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count, (wordCellValue source derivative candidate duration cell).natAbs

theorem field_capacity : 64 * 2 ^ 4198 < radix ^ 66 := by
  calc
    _ = 2 ^ 4204 := by change 2 ^ 6 * 2 ^ 4198 = _; rw [← pow_add]
    _ < radix ^ 66 := by
      change 2 ^ 4204 < (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

end Navier.SourceProofs.Arithmetic.EndpointJump

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.cell_size_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.cell_size_bound

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.cell_capacity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.cell_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.cellValue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.cellValue

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.cell_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.cell_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.finite_spec

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.finite_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.finite_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.wordCellValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.wordCellValue

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.partialNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.partialNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.EndpointJump.field_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.EndpointJump.field_capacity
