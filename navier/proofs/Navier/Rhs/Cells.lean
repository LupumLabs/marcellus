import Navier.Rhs.Admission
import Navier.Arithmetic.Signed
import Navier.Tolerance

/-! The five generated cell contributions fit the signed scratch registers. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.Signed
open reference.signed
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.rhs
open Navier.SourceProofs.Arithmetic.DecodedProduct

namespace Navier.SourceProofs.RhsAudit

set_option exponentiation.threshold 8192

structure StateValid (state : Admitted) : Prop where
  minimum : 3 ≤ state.cells.val
  maximum : state.cells.val ≤ 64
  right : MagnitudeValid state.right
  left : MagnitudeValid state.left
  fields : ∀ cell : Fin 64, cell.val < state.cells.val →
    MagnitudeValid (fieldAt state.source cell).magnitude ∧
    MagnitudeValid (fieldAt state.derivative cell).magnitude

theorem decoded_state_valid (words : Words) (state : Admitted) (valid : DecodedInput words state) :
    StateValid state := by
  refine ⟨valid.minimum, valid.maximum, valid.right.2.2, valid.left.2.2, ?_⟩
  intro cell inside
  exact ⟨decoded_valid _ _ (valid.fields cell inside).1,
    decoded_valid _ _ (valid.fields cell inside).2⟩

def previousCell {count : Nat} (cell : Fin count) : Fin count :=
  ⟨if cell.val = 0 then count - 1 else cell.val - 1, by split <;> omega⟩

def nextCell {count : Nat} (cell : Fin count) : Fin count :=
  ⟨(cell.val + 1) % count, Nat.mod_lt _ (by have := cell.isLt; omega)⟩

def storageCell (state : Admitted) (valid : StateValid state) (cell : Fin state.cells.val) : Fin 64 :=
  ⟨cell.val, Nat.lt_of_lt_of_le cell.isLt valid.maximum⟩

def cellValue (state : Admitted) (valid : StateValid state) (cell : Fin state.cells.val) : Int :=
  let source := fun index => scaledFinite (fieldAt state.source (storageCell state valid index))
  (scaledMagnitude state.right : Int) * source (previousCell cell) +
    (scaledMagnitude state.left : Int) * source (nextCell cell) -
    (scaledMagnitude state.right : Int) * source cell -
    (scaledMagnitude state.left : Int) * source cell -
    (2 ^ 1074 : Int) * scaledFinite (fieldAt state.derivative (storageCell state valid cell))

theorem cell_size_bound : 5 * 2 ^ 4196 < 2 ^ 4199 := by
  calc
    5 * 2 ^ 4196 < 2 ^ 3 * 2 ^ 4196 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ 4199 := by rw [← pow_add]

theorem cell_capacity : 5 * 2 ^ 4196 < radix ^ 66 := by
  refine cell_size_bound.trans_le ?_
  show 2 ^ 4199 ≤ radix ^ 66
  change 2 ^ 4199 ≤ (2 ^ 64) ^ 66
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem signed_product_bounded (sum : SignedSum) (count : Nat) (within : count < 5)
    (prior : sumSize sum ≤ count * 2 ^ 4196) (rate : binary64.Nonnegative)
    (value : binary64.Finite) (subtract : Bool)
    (rate_valid : MagnitudeValid rate) (value_valid : MagnitudeValid value.magnitude) :
    ∃ next, SignedSum.product sum rate value subtract = ok (.Ok (), next) ∧
      sumSize next ≤ (count + 1) * 2 ^ 4196 ∧
      sumValue next = sumValue sum +
        (if subtract then -((scaledMagnitude rate : Int) * scaledFinite value)
         else (scaledMagnitude rate : Int) * scaledFinite value) := by
  exact Signed.product_bounded sum count prior rate value subtract rate_valid value_valid
    ((Nat.mul_le_mul_right _ (by omega : count + 1 ≤ 5)).trans_lt cell_capacity)

theorem cell_residual_spec (state : Admitted) (valid : StateValid state) (cell : Std.Usize)
    (inside : cell.val < state.cells.val) :
    ∃ numerator, Admitted.cell_residual state cell = ok (.Ok numerator) ∧
      denote numerator = (cellValue state valid ⟨cell.val, inside⟩).natAbs ∧
      denote numerator < 2 ^ 4199 := by
  have minimum := valid.minimum
  have maximum := valid.maximum
  let index : Fin state.cells.val := ⟨cell.val, inside⟩
  obtain ⟨previous, previous_call, previous_value⟩ :
      ∃ previous : Std.Usize,
        (if cell = 0#usize then do
          let previous ← state.cells - 1#usize
          ok (state, previous)
        else do
          let previous ← cell - 1#usize
          ok (state, previous)) = ok (state, previous) ∧
        previous.val = (previousCell index).val := by
    by_cases zero : cell = 0#usize
    · obtain ⟨previous, called, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := state.cells) (y := 1#usize) (by scalar_tac))
      refine ⟨previous, by simp only [if_pos zero, called, bind_tc_ok], ?_⟩
      simp only [previousCell, index]
      have zero_value : cell.val = 0 := by scalar_tac
      simp only [zero_value, ↓reduceIte]
      scalar_tac
    · obtain ⟨previous, called, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := cell) (y := 1#usize) (by scalar_tac))
      refine ⟨previous, by simp only [if_neg zero, called, bind_tc_ok], ?_⟩
      simp only [previousCell, index]
      have nonzero : cell.val ≠ 0 := by scalar_tac
      rw [if_neg nonzero]
      scalar_tac
  obtain ⟨successor, successor_call, successor_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
  obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec (x := successor) (y := state.cells) (by scalar_tac))
  have next_index : next.val = (nextCell index).val := by
    change next.val = successor.val % state.cells.val at next_value
    change successor.val = cell.val + 1 at successor_value
    simpa only [successor_value, nextCell, index] using next_value
  have previous_inside : previous.val < state.cells.val := previous_value ▸ (previousCell index).isLt
  have next_inside : next.val < state.cells.val := next_index ▸ (nextCell index).isLt
  obtain ⟨previous_source, previous_read, previous_at⟩ := spec_imp_exists
    (Array.index_usize_spec state.source previous (by scalar_tac))
  obtain ⟨next_source, next_read, next_at⟩ := spec_imp_exists
    (Array.index_usize_spec state.source next (by scalar_tac))
  obtain ⟨current_source, current_read, current_at⟩ := spec_imp_exists
    (Array.index_usize_spec state.source cell (by scalar_tac))
  obtain ⟨derivative, derivative_read, derivative_at⟩ := spec_imp_exists
    (Array.index_usize_spec state.derivative cell (by scalar_tac))
  have previous_exact : previous_source = fieldAt state.source (storageCell state valid (previousCell index)) := by
    simpa only [fieldAt, storageCell, previous_value] using previous_at
  have next_exact : next_source = fieldAt state.source (storageCell state valid (nextCell index)) := by
    simpa only [fieldAt, storageCell, next_index] using next_at
  have current_exact : current_source = fieldAt state.source (storageCell state valid index) := current_at
  have derivative_exact : derivative = fieldAt state.derivative (storageCell state valid index) := derivative_at
  have previous_valid : MagnitudeValid previous_source.magnitude := by
    rw [previous_exact]
    exact (valid.fields _ (previousCell index).isLt).1
  have next_valid : MagnitudeValid next_source.magnitude := by
    rw [next_exact]
    exact (valid.fields _ (nextCell index).isLt).1
  have current_valid : MagnitudeValid current_source.magnitude := by
    rw [current_exact]
    exact (valid.fields _ inside).1
  have derivative_valid : MagnitudeValid derivative.magnitude := by
    rw [derivative_exact]
    exact (valid.fields _ inside).2
  obtain ⟨sum1, call1, size1, value1⟩ := signed_product_bounded emptySum 0 (by decide)
    (by rw [empty_sum_size]; exact Nat.le_refl _) state.right previous_source false valid.right previous_valid
  obtain ⟨sum2, call2, size2, value2⟩ := signed_product_bounded sum1 1 (by decide)
    size1 state.left next_source false valid.left next_valid
  obtain ⟨sum3, call3, size3, value3⟩ := signed_product_bounded sum2 2 (by decide)
    size2 state.right current_source true valid.right current_valid
  obtain ⟨sum4, call4, size4, value4⟩ := signed_product_bounded sum3 3 (by decide)
    size3 state.left current_source true valid.left current_valid
  obtain ⟨sum5, call5, size5, value5⟩ := signed_product_bounded sum4 4 (by decide)
    size4 one derivative true one_valid derivative_valid
  obtain ⟨numerator, magnitude_call, magnitude⟩ := spec_imp_exists (signed_magnitude_spec sum5)
  have exact_sum : sumValue sum5 = cellValue state valid index := by
    rw [value5, value4, value3, value2, value1]
    simp only [empty_sum_value, Bool.false_eq_true, ↓reduceIte, zero_add,
      one_magnitude, Nat.cast_pow, Nat.cast_ofNat, previous_exact, next_exact,
      current_exact, derivative_exact, cellValue]
    ring
  refine ⟨numerator, ?_, magnitude.trans (congrArg Int.natAbs exact_sum), ?_⟩
  · dsimp only [emptySum] at call1
    simp! only [Admitted.cell_residual, previous_call, bind_tc_ok, successor_call, next_call,
      previous_read, call1, core.result.Result.Insts.CoreOpsTry.branch,
      next_read, call2, current_read, call3, call4, derivative_read, one_call, call5, magnitude_call]
  · rw [magnitude]
    exact (signed_magnitude_bound sum5).trans_lt (size5.trans_lt cell_size_bound)

end Navier.SourceProofs.RhsAudit

/-- info: 'Navier.SourceProofs.RhsAudit.StateValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.StateValid

/-- info: 'Navier.SourceProofs.RhsAudit.decoded_state_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.decoded_state_valid

/-- info: 'Navier.SourceProofs.RhsAudit.previousCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.previousCell

/-- info: 'Navier.SourceProofs.RhsAudit.nextCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.nextCell

/-- info: 'Navier.SourceProofs.RhsAudit.storageCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.storageCell

/-- info: 'Navier.SourceProofs.RhsAudit.cellValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cellValue

/-- info: 'Navier.SourceProofs.RhsAudit.cell_size_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cell_size_bound

/-- info: 'Navier.SourceProofs.RhsAudit.cell_capacity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cell_capacity

/-- info: 'Navier.SourceProofs.RhsAudit.signed_product_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.signed_product_bounded

/-- info: 'Navier.SourceProofs.RhsAudit.cell_residual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cell_residual_spec
