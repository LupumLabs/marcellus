import Navier.Program.Run

/-! Reservation precedes effects; ordinary public returns expose the actual finite run. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations] [operations : ProgramOperations]
variable (cancel : core.ops.function.FnMut C Unit Bool) (program : hybrid.program.Program)
  (simulation : Simulation) (policy : InventoryPolicy) (work : InventoryBudget)
  (credit : Fuel) (cancelled : C)

def capacity : Usize :=
  core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len program.instructions) credit.remaining

def initial : Cursor C :=
  cursor (if program.instructions.val.isEmpty then .Stop else .Instruction 0#usize)
    simulation work credit.remaining cancelled (alloc.vec.Vec.new Step)

abbrev ExecutionReturn := core.result.Result (Execution Unit) alloc.collections.TryReserveError ×
  Simulation × InventoryBudget × Fuel

def finish (returned : Returned) : ExecutionReturn :=
  (.Ok ⟨returned.2.2.2.1, returned.2.2.2.2⟩, returned.1, returned.2.1, ⟨returned.2.2.1⟩)

theorem execute_source :
    hybrid.program.Program.execute cancel program simulation policy work credit cancelled = (do
      let reservation ← operations.reserve (alloc.vec.Vec.new Step) (capacity program credit)
      match reservation with
      | .Err error => ok (.Err error, simulation, work, credit)
      | .Ok () => do
        let returned ← run cancel program.instructions policy (initial program simulation work credit cancelled)
        ok (finish returned)) := by
  obtain ⟨amount, limited, same⟩ := WP.spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec (alloc.vec.Vec.len program.instructions) credit.remaining)
  subst amount
  unfold hybrid.program.Program.execute
  simp! only [limited, bind_tc_ok, NavierSource.alloc.vec.Vec.try_reserve_exact, bind_assoc_eq, capacity]
  congr 1
  funext reservation
  cases reservation with
  | Err error => rfl
  | Ok value =>
    cases value
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      NavierSource.alloc.vec.Vec.is_empty]
    split <;> rename_i empty <;> simp only [initial, empty, ↓reduceIte, bind_tc_ok, run_source]
    all_goals
      congr 1

variable {cancel program simulation policy work credit cancelled}

theorem execute_returned (returned : ExecutionReturn)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled = ok returned) :
    (∃ error, operations.reserve (alloc.vec.Vec.new Step) (capacity program credit) = ok (.Err error) ∧
      returned = (.Err error, simulation, work, credit)) ∨
    (operations.reserve (alloc.vec.Vec.new Step) (capacity program credit) = ok (.Ok ()) ∧
      ∃ value, Nonempty (Run cancel program.instructions policy (initial program simulation work credit cancelled) value) ∧
        returned = finish value) := by
  rw [execute_source] at actual
  cases reserved : operations.reserve (alloc.vec.Vec.new Step) (capacity program credit) with
  | fail error => simp only [reserved] at actual; contradiction
  | div => simp only [reserved] at actual; contradiction
  | ok decision =>
    cases decision with
    | Err error =>
      simp only [reserved, bind_tc_ok, Result.ok.injEq] at actual
      exact .inl ⟨error, rfl, actual.symm⟩
    | Ok trivial =>
      cases trivial
      cases executed : run cancel program.instructions policy (initial program simulation work credit cancelled) with
      | fail error => simp only [reserved, bind_tc_ok, executed] at actual; contradiction
      | div => simp only [reserved, bind_tc_ok, executed] at actual; contradiction
      | ok value =>
        simp only [reserved, bind_tc_ok, executed, Result.ok.injEq] at actual
        exact .inr ⟨rfl, value, of_return _ _ executed, actual.symm⟩

theorem execute_of_run (returned : Returned)
    (reserved : operations.reserve (alloc.vec.Vec.new Step) (capacity program credit) = ok (.Ok ()))
    (history : Run cancel program.instructions policy (initial program simulation work credit cancelled) returned) :
    hybrid.program.Program.execute cancel program simulation policy work credit cancelled = ok (finish returned) := by
  rw [execute_source, reserved]
  simp only [bind_tc_ok, history.erases]

theorem execute_accounting (execution : Execution Unit) (returned : Simulation) (checks : InventoryBudget) (remaining : Fuel)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    remaining.remaining.val + execution.steps.val.length + refusalCost execution.termination = credit.remaining.val ∧
    returned.gate = simulation.gate ∧ returned.model = simulation.model ∧
    returned.initial_inventory = simulation.initial_inventory ∧ returned.tolerance = simulation.tolerance := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨history⟩, same⟩
  · cases impossible
  · rcases value with ⟨owner, work, remainingFuel, steps, termination⟩
    simp only [finish, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨count, suffix, words, length⟩ := history.accounting
    have frame := history.frame
    simp only [initial, receipts, cursor, alloc.vec.Vec.new, List.nil_append] at words
    simp only [initial, fuel, cursor] at count
    rw [words, length]
    exact ⟨count, frame⟩

theorem allocation_refused (error : alloc.collections.TryReserveError)
    (refused : operations.reserve (alloc.vec.Vec.new Step) (capacity program credit) = ok (.Err error)) :
    hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Err error, simulation, work, credit) := by
  rw [execute_source, refused]
  rfl

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.capacity
/-- info: 'Navier.SourceProofs.Program.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.initial
/-- info: 'Navier.SourceProofs.Program.ExecutionReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.ExecutionReturn
/-- info: 'Navier.SourceProofs.Program.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.finish
/-- info: 'Navier.SourceProofs.Program.execute_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_source
/-- info: 'Navier.SourceProofs.Program.execute_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_returned
/-- info: 'Navier.SourceProofs.Program.execute_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_of_run
/-- info: 'Navier.SourceProofs.Program.execute_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_accounting
/-- info: 'Navier.SourceProofs.Program.allocation_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.allocation_refused
