import Navier.Rhs.Cells

/-! The generated traversal returns the complete stored-word discrepancy. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic.Signed
open reference.signed
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.rhs
open Navier.SourceProofs.Arithmetic.DecodedProduct

namespace Navier.SourceProofs.RhsAudit

set_option exponentiation.threshold 8192

def cellTerm (state : Admitted) (valid : StateValid state) (cell : Nat) : Nat :=
  if inside : cell < state.cells.val then (cellValue state valid ⟨cell, inside⟩).natAbs else 0

def partialNumerator (state : Admitted) (valid : StateValid state) (count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count, cellTerm state valid cell

theorem field_capacity : 64 * 2 ^ 4199 < radix ^ 66 := by
  calc
    64 * 2 ^ 4199 = 2 ^ 4205 := by
      change 2 ^ 6 * 2 ^ 4199 = 2 ^ 4205
      rw [← pow_add]
    _ < radix ^ 66 := by
      change 2 ^ 4205 < (2 ^ 64) ^ 66
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem residual_spec (state : Admitted) (valid : StateValid state) :
    Admitted.residual state ⦃ returned =>
      ∃ numerator, returned = .Ok numerator ∧
        denote numerator = partialNumerator state valid state.cells.val ∧
        denote numerator < 2 ^ 4205 ⦄ := by
  unfold Admitted.residual Admitted.residual_loop
  apply loop.spec_decr_nat
    (measure := fun (_, cell) => state.cells.val - cell.val)
    (inv := fun (numerator, cell) => cell.val ≤ state.cells.val ∧
      denote numerator = partialNumerator state valid cell.val ∧
      ((cell.val = 0 ∧ denote numerator = 0) ∨ denote numerator < cell.val * 2 ^ 4199))
    (post := fun returned => ∃ numerator, returned = .Ok numerator ∧
      denote numerator = partialNumerator state valid state.cells.val ∧ denote numerator < 2 ^ 4205)
    (body := fun (numerator, cell) => Admitted.residual_loop.body state state.cells state.right state.left
      state.source state.derivative numerator cell)
    (x := (⟨Array.repeat 66#usize 0#u64⟩, 0#usize))
  · rintro ⟨numerator, cell⟩ ⟨count, arithmetic, bound⟩
    dsimp only
    have maximum := valid.maximum
    by_cases inside : cell.val < state.cells.val
    · have active : cell < state.cells := by scalar_tac
      obtain ⟨term, term_call, term_value, term_bound⟩ := cell_residual_spec state valid cell inside
      have current_bound : denote numerator ≤ cell.val * 2 ^ 4199 := by
        rcases bound with ⟨zero, empty⟩ | bound
        · simp only [zero, empty, zero_mul, Nat.le_refl]
        · exact Nat.le_of_lt bound
      have next_bound : denote numerator + denote term < (cell.val + 1) * 2 ^ 4199 := by
        calc
          _ < cell.val * 2 ^ 4199 + 2 ^ 4199 := Nat.add_lt_add_of_le_of_lt current_bound term_bound
          _ = _ := by ring
      have fits : denote numerator + denote term < radix ^ 66 :=
        (next_bound.trans_le (Nat.mul_le_mul_right _ (by omega : cell.val + 1 ≤ 64))).trans field_capacity
      obtain ⟨⟨status, updated⟩, added, success, updated_value⟩ := spec_imp_exists (add_exact numerator term fits)
      dsimp only at success updated_value
      subst status
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      simp! only [Admitted.residual_loop.body, if_pos active, term_call, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch, added, advanced, spec_ok]
      refine ⟨⟨by omega, ?_, Or.inr ?_⟩, by omega⟩
      · rw [updated_value, arithmetic, next_count]
        simp only [partialNumerator, Finset.sum_range_succ, cellTerm, dif_pos inside, term_value]
      · rw [updated_value, next_count]
        exact next_bound
    · have finished : ¬cell < state.cells := by scalar_tac
      have final_count : cell.val = state.cells.val := by omega
      simp only [Admitted.residual_loop.body, if_neg finished, spec_ok]
      refine ⟨numerator, rfl, by simpa only [final_count] using arithmetic, ?_⟩
      have minimum := valid.minimum
      have strict : denote numerator < cell.val * 2 ^ 4199 := by
        rcases bound with ⟨zero, _⟩ | bound
        · omega
        · exact bound
      calc
        _ < cell.val * 2 ^ 4199 := strict
        _ ≤ 64 * 2 ^ 4199 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 4205 := by
          change 2 ^ 6 * 2 ^ 4199 = 2 ^ 4205
          rw [← pow_add]
  · have zero := Tolerance.value_repeat_zero (N := 66#usize) 66 (by decide)
    refine ⟨Nat.zero_le _, ?_, Or.inl ⟨rfl, zero⟩⟩
    change value (Array.repeat 66#usize 0#u64).val 66 = partialNumerator state valid 0
    simpa only [partialNumerator, Finset.range_zero, Finset.sum_empty] using zero

def wordCellValue (words : Words) (cell : Nat) : Int :=
  let previous := if cell = 0 then words.source.val.length - 1 else cell - 1
  let next := (cell + 1) % words.source.val.length
  (Word.magnitude words.right_rate : Int) * signedWord words.source.val[previous]! +
    (Word.magnitude words.left_rate : Int) * signedWord words.source.val[next]! -
    (Word.magnitude words.right_rate : Int) * signedWord words.source.val[cell]! -
    (Word.magnitude words.left_rate : Int) * signedWord words.source.val[cell]! -
    (2 ^ 1074 : Int) * signedWord words.derivative.val[cell]!

def wordNumerator (words : Words) : Nat :=
  ∑ cell ∈ Finset.range words.source.val.length, (wordCellValue words cell).natAbs

theorem cell_value_words (words : Words) (state : Admitted) (decoded : DecodedInput words state)
    (valid : StateValid state) (cell : Fin state.cells.val) :
    cellValue state valid cell = wordCellValue words cell.val := by
  have count : state.cells.val = words.source.val.length := congrArg UScalar.val decoded.count
  have right : scaledMagnitude state.right = Word.magnitude words.right_rate := decoded.right.2.1
  have left : scaledMagnitude state.left = Word.magnitude words.left_rate := decoded.left.2.1
  have previous := decoded_signed _ _ (decoded.fields (storageCell state valid (previousCell cell)) (previousCell cell).isLt).1
  have next := decoded_signed _ _ (decoded.fields (storageCell state valid (nextCell cell)) (nextCell cell).isLt).1
  have current := decoded_signed _ _ (decoded.fields (storageCell state valid cell) cell.isLt).1
  have derivative := decoded_signed _ _ (decoded.fields (storageCell state valid cell) cell.isLt).2
  dsimp only [cellValue]
  rw [right, left, previous, next, current, derivative]
  simp only [wordCellValue, storageCell, previousCell, nextCell, count]

theorem numerator_words (words : Words) (state : Admitted) (decoded : DecodedInput words state)
    (valid : StateValid state) :
    partialNumerator state valid state.cells.val = wordNumerator words := by
  have count : state.cells.val = words.source.val.length := congrArg UScalar.val decoded.count
  unfold partialNumerator wordNumerator
  rw [← count]
  apply Finset.sum_congr rfl
  intro cell inside
  have bound : cell < state.cells.val := Finset.mem_range.mp inside
  simp only [cellTerm, dif_pos bound, cell_value_words words state decoded valid]

theorem compute_spec (words : Words) :
    compute words ⦃ returned => match returned with
      | .Ok numerator => InputAdmitted words ∧ denote numerator = wordNumerator words ∧
          denote numerator < 2 ^ 4205
      | .Err _ => ¬InputAdmitted words ⦄ := by
  obtain ⟨admission, admitted, checked⟩ := spec_imp_exists (admit_spec words)
  unfold compute
  rw [admitted, bind_tc_ok]
  cases admission with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact checked
  | Ok state =>
    let valid := decoded_state_valid words state checked
    obtain ⟨result, called, numerator, success, arithmetic, bound⟩ := spec_imp_exists (residual_spec state valid)
    subst result
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, called, spec_ok]
    exact ⟨decoded_input_admitted words state checked,
      arithmetic.trans (numerator_words words state checked valid), bound⟩

theorem compute_admitted (words : Words) (valid : InputAdmitted words) :
    ∃ numerator, compute words = ok (.Ok numerator) ∧ denote numerator = wordNumerator words ∧
      denote numerator < 2 ^ 4205 := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (compute_spec words)
  cases result with
  | Ok numerator => exact ⟨numerator, called, specification.2⟩
  | Err error => exact False.elim (specification valid)

theorem evaluate_admitted (words : Words) (valid : InputAdmitted words) (budget : AuditBudget)
    (available : 0 < budget.remaining.val) :
    ∃ residual next, evaluate words budget = ok (.Ok residual, next) ∧
      residual.words = words ∧ next.remaining.val + 1 = budget.remaining.val ∧
      denote residual.numerator = wordNumerator words ∧ denote residual.numerator < 2 ^ 4205 := by
  obtain ⟨numerator, computed, arithmetic, bound⟩ := compute_admitted words valid
  obtain ⟨remaining, debit, charged⟩ := charge_available budget available
  refine ⟨⟨words, numerator⟩, ⟨remaining⟩, ?_, rfl, debit, arithmetic, bound⟩
  simp! only [evaluate, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    AuditAttempt.evaluate, computed]

theorem successful_numerator (words : Words) (budget next : AuditBudget) (residual : Residual)
    (actual : evaluate words budget = ok (.Ok residual, next)) :
    residual.words = words ∧ next.remaining.val + 1 = budget.remaining.val ∧
      InputAdmitted words ∧ denote residual.numerator = wordNumerator words ∧
      denote residual.numerator < 2 ^ 4205 := by
  obtain ⟨debit, retained, computed⟩ := successful_return words budget next residual actual
  have specification := compute_spec words
  simp only [computed, spec_ok] at specification
  exact ⟨retained, debit, specification⟩

theorem evaluate_spec (words : Words) (budget : AuditBudget) :
    evaluate words budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        match returned.1 with
        | .Ok residual => residual.words = words ∧ InputAdmitted words ∧
            denote residual.numerator = wordNumerator words ∧ denote residual.numerator < 2 ^ 4205
        | .Err _ => ¬InputAdmitted words ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [evaluate_exhausted words budget empty, spec_ok, if_pos empty]
  have available : 0 < budget.remaining.val := by scalar_tac
  obtain ⟨remaining, debit, charged⟩ := charge_available budget available
  obtain ⟨result, computed, specification⟩ := spec_imp_exists (compute_spec words)
  cases result with
  | Ok numerator =>
    simp! only [evaluate, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuditAttempt.evaluate, computed, spec_ok, if_neg empty]
    exact ⟨debit, trivial, specification⟩
  | Err error =>
    simp! only [evaluate, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      AuditAttempt.evaluate, computed,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, if_neg empty]
    exact ⟨debit, specification⟩

end Navier.SourceProofs.RhsAudit

/-- info: 'Navier.SourceProofs.RhsAudit.cellTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cellTerm

/-- info: 'Navier.SourceProofs.RhsAudit.partialNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.partialNumerator

/-- info: 'Navier.SourceProofs.RhsAudit.field_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.field_capacity

/-- info: 'Navier.SourceProofs.RhsAudit.residual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.residual_spec

/-- info: 'Navier.SourceProofs.RhsAudit.wordCellValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.wordCellValue

/-- info: 'Navier.SourceProofs.RhsAudit.wordNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.wordNumerator

/-- info: 'Navier.SourceProofs.RhsAudit.cell_value_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.cell_value_words

/-- info: 'Navier.SourceProofs.RhsAudit.numerator_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.numerator_words

/-- info: 'Navier.SourceProofs.RhsAudit.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.compute_spec

/-- info: 'Navier.SourceProofs.RhsAudit.compute_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.compute_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.evaluate_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.evaluate_admitted

/-- info: 'Navier.SourceProofs.RhsAudit.successful_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.successful_numerator

/-- info: 'Navier.SourceProofs.RhsAudit.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsAudit.evaluate_spec
