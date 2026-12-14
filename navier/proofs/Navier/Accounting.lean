import Navier.Source.Funs

/-! Checker credit returns. Composition with the live checker remains separate. -/

open Aeneas Aeneas.Std Result WP
open NavierSource.inventory

namespace Navier.SourceProofs.Accounting

theorem charge_exhausted (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    InventoryBudget.charge budget = ok (.Err .Work, budget) := by
  cases budget
  cases empty
  rfl

theorem charge_available (budget : InventoryBudget) (available : 0 < budget.remaining.val) :
    ∃ remaining, remaining.val + 1 = budget.remaining.val ∧
      InventoryBudget.charge budget = ok (.Ok (), ⟨remaining⟩) := by
  obtain ⟨remaining, subtracted, value, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := budget.remaining) (y := 1#u64) (by scalar_tac))
  refine ⟨remaining, by scalar_tac, ?_⟩
  simp! only [InventoryBudget.charge, U64.checked_sub, core.num.checked_sub_UScalar,
    subtracted, Option.ofResult, lift, bind_tc_ok]

def Charged (original : InventoryBudget)
    (returned : core.result.Result Unit InventoryError × InventoryBudget) : Prop :=
  if original.remaining = 0#u64 then returned = (.Err .Work, original)
  else returned.1 = .Ok () ∧ returned.2.remaining.val + 1 = original.remaining.val

theorem charge_ordinary (budget : InventoryBudget) :
    ∃ returned, InventoryBudget.charge budget = ok returned ∧ Charged budget returned := by
  by_cases empty : budget.remaining = 0#u64
  · exact ⟨(.Err .Work, budget), charge_exhausted budget empty, by simp [Charged, empty]⟩
  · obtain ⟨remaining, count, actual⟩ := charge_available budget (by scalar_tac)
    exact ⟨(.Ok (), ⟨remaining⟩), actual, by simp [Charged, empty, count]⟩

theorem charge_refusal_iff (budget returned : InventoryBudget) (error : InventoryError) :
    InventoryBudget.charge budget = ok (.Err error, returned) ↔
      budget.remaining = 0#u64 ∧ error = .Work ∧ returned = budget := by
  obtain ⟨result, actual, charged⟩ := charge_ordinary budget
  by_cases empty : budget.remaining = 0#u64
  · simp only [Charged, if_pos empty] at charged
    rw [charged] at actual
    simp [actual, empty, eq_comm]
  · simp only [Charged, if_neg empty] at charged
    rcases result with ⟨status, remaining⟩
    rcases charged with ⟨rfl, _⟩
    simp [actual, empty]

theorem exhausted_retry (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    (do
      let (_, returned) ← InventoryBudget.charge budget
      InventoryBudget.charge returned) = ok (.Err .Work, budget) := by
  simp [charge_exhausted budget empty]

theorem last_credit_retry (budget : InventoryBudget) (last : budget.remaining = 1#u64) :
    (do
      let (first, returned) ← InventoryBudget.charge budget
      let second ← InventoryBudget.charge returned
      ok (first, second)) = ok (.Ok (), .Err .Work, InventoryBudget.mk 0#u64) := by
  obtain ⟨remaining, count, actual⟩ := charge_available budget (by scalar_tac)
  have spent : remaining = 0#u64 := by scalar_tac
  subst remaining
  simp [actual, charge_exhausted ⟨0#u64⟩ rfl]

end Navier.SourceProofs.Accounting

/-- info: 'Navier.SourceProofs.Accounting.charge_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.charge_exhausted
/-- info: 'Navier.SourceProofs.Accounting.charge_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.charge_available
/-- info: 'Navier.SourceProofs.Accounting.charge_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.charge_ordinary
/-- info: 'Navier.SourceProofs.Accounting.charge_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.charge_refusal_iff
/-- info: 'Navier.SourceProofs.Accounting.exhausted_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.exhausted_retry
/-- info: 'Navier.SourceProofs.Accounting.last_credit_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accounting.last_credit_retry
