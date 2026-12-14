import Navier.ArithmeticSource.Funs

/-! Actual paid-attempt gates return their complete updated budget receivers. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.transport.periodic.audit.affine.time.guard
open reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.GuardBudgets

theorem cell_remaining_eq (budget : CellGuardBudget) :
    CellGuardBudget.impl.remaining budget = ok budget.remaining := rfl

theorem cell_charge_zero (budget : CellGuardBudget) (empty : budget.remaining = 0#usize) :
    CellGuardBudget.charge budget = ok (.Err .Exhausted, budget) := by
  simp only [CellGuardBudget.charge, if_pos empty]

theorem cell_charge_positive (budget : CellGuardBudget) (positive : 0 < budget.remaining.val) :
    ∃ remaining, CellGuardBudget.charge budget = ok (.Ok (), ⟨remaining⟩) ∧
      remaining.val + 1 = budget.remaining.val := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  obtain ⟨remaining, decremented, arithmetic⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
  refine ⟨remaining, ?_, ?_⟩
  · simp only [CellGuardBudget.charge, if_neg nonempty, decremented, bind_tc_ok]
  · scalar_tac

theorem cell_charge_spec (budget : CellGuardBudget) :
    CellGuardBudget.charge budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.1 = .Ok () ∧ returned.2.remaining.val + 1 = budget.remaining.val ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [cell_charge_zero budget empty, spec_ok, if_pos empty]
  · have positive : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨remaining, called, arithmetic⟩ := cell_charge_positive budget positive
    simp only [called, spec_ok, if_neg empty]
    exact ⟨trivial, arithmetic⟩

theorem cell_charge_total (budget : CellGuardBudget) :
    ∃ returned, CellGuardBudget.charge budget = ok returned := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (cell_charge_spec budget)
  exact ⟨returned, called⟩

theorem cell_charge_success_iff (budget updated : CellGuardBudget) :
    CellGuardBudget.charge budget = ok (.Ok (), updated) ↔
      updated.remaining.val + 1 = budget.remaining.val := by
  constructor
  · intro called
    have checked := cell_charge_spec budget
    simp only [called, spec_ok] at checked
    by_cases empty : budget.remaining = 0#usize
    · simp only [if_pos empty, Prod.mk.injEq, reduceCtorEq, false_and] at checked
    · simp only [if_neg empty] at checked
      exact checked.2
  · intro arithmetic
    have positive : 0 < budget.remaining.val := by omega
    obtain ⟨remaining, called, debit⟩ := cell_charge_positive budget positive
    have same : remaining = updated.remaining := by scalar_tac
    simpa only [same] using called

theorem cell_charge_refusal_iff (budget updated : CellGuardBudget) (error : CellGuardError) :
    CellGuardBudget.charge budget = ok (.Err error, updated) ↔
      budget.remaining = 0#usize ∧ error = .Exhausted ∧ updated = budget := by
  constructor
  · intro called
    have checked := cell_charge_spec budget
    simp only [called, spec_ok] at checked
    by_cases empty : budget.remaining = 0#usize
    · simp only [if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq] at checked
      exact ⟨empty, checked⟩
    · simp only [if_neg empty, reduceCtorEq, false_and] at checked
  · rintro ⟨empty, exhausted, unchanged⟩
    rw [exhausted, unchanged]
    exact cell_charge_zero budget empty

theorem cell_no_runtime_failure (budget : CellGuardBudget) (error : Aeneas.Std.Error) :
    CellGuardBudget.charge budget ≠ .fail error := by
  obtain ⟨returned, called⟩ := cell_charge_total budget
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem cell_no_divergence (budget : CellGuardBudget) : CellGuardBudget.charge budget ≠ .div := by
  obtain ⟨returned, called⟩ := cell_charge_total budget
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem polygon_remaining_eq (budget : PolygonBudget) :
    PolygonBudget.impl.remaining budget = ok budget.remaining := rfl

theorem polygon_charge_zero (budget : PolygonBudget) (empty : budget.remaining = 0#usize) :
    PolygonBudget.charge budget = ok (.Err .Exhausted, budget) := by
  simp only [PolygonBudget.charge, if_pos empty]

theorem polygon_charge_positive (budget : PolygonBudget) (positive : 0 < budget.remaining.val) :
    ∃ remaining, PolygonBudget.charge budget = ok (.Ok (), ⟨remaining⟩) ∧
      remaining.val + 1 = budget.remaining.val := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  obtain ⟨remaining, decremented, arithmetic⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
  refine ⟨remaining, ?_, ?_⟩
  · simp only [PolygonBudget.charge, if_neg nonempty, decremented, bind_tc_ok]
  · scalar_tac

theorem polygon_charge_spec (budget : PolygonBudget) :
    PolygonBudget.charge budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.1 = .Ok () ∧ returned.2.remaining.val + 1 = budget.remaining.val ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [polygon_charge_zero budget empty, spec_ok, if_pos empty]
  · have positive : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨remaining, called, arithmetic⟩ := polygon_charge_positive budget positive
    simp only [called, spec_ok, if_neg empty]
    exact ⟨trivial, arithmetic⟩

theorem polygon_charge_total (budget : PolygonBudget) :
    ∃ returned, PolygonBudget.charge budget = ok returned := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (polygon_charge_spec budget)
  exact ⟨returned, called⟩

theorem polygon_charge_success_iff (budget updated : PolygonBudget) :
    PolygonBudget.charge budget = ok (.Ok (), updated) ↔
      updated.remaining.val + 1 = budget.remaining.val := by
  constructor
  · intro called
    have checked := polygon_charge_spec budget
    simp only [called, spec_ok] at checked
    by_cases empty : budget.remaining = 0#usize
    · simp only [if_pos empty, Prod.mk.injEq, reduceCtorEq, false_and] at checked
    · simp only [if_neg empty] at checked
      exact checked.2
  · intro arithmetic
    have positive : 0 < budget.remaining.val := by omega
    obtain ⟨remaining, called, debit⟩ := polygon_charge_positive budget positive
    have same : remaining = updated.remaining := by scalar_tac
    simpa only [same] using called

theorem polygon_charge_refusal_iff (budget updated : PolygonBudget) (error : PolygonError) :
    PolygonBudget.charge budget = ok (.Err error, updated) ↔
      budget.remaining = 0#usize ∧ error = .Exhausted ∧ updated = budget := by
  constructor
  · intro called
    have checked := polygon_charge_spec budget
    simp only [called, spec_ok] at checked
    by_cases empty : budget.remaining = 0#usize
    · simp only [if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq] at checked
      exact ⟨empty, checked⟩
    · simp only [if_neg empty, reduceCtorEq, false_and] at checked
  · rintro ⟨empty, exhausted, unchanged⟩
    rw [exhausted, unchanged]
    exact polygon_charge_zero budget empty

theorem polygon_no_runtime_failure (budget : PolygonBudget) (error : Aeneas.Std.Error) :
    PolygonBudget.charge budget ≠ .fail error := by
  obtain ⟨returned, called⟩ := polygon_charge_total budget
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem polygon_no_divergence (budget : PolygonBudget) : PolygonBudget.charge budget ≠ .div := by
  obtain ⟨returned, called⟩ := polygon_charge_total budget
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

end Navier.SourceProofs.Arithmetic.GuardBudgets

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_remaining_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_remaining_eq

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_positive

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_total

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_charge_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.cell_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.cell_no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_remaining_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_remaining_eq

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_positive

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_total

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_charge_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgets.polygon_no_divergence
