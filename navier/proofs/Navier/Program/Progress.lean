import Navier.Program.Admission
import Navier.Program.Execution
import Navier.Program.Stop

/-! Admitted forward targets bound every reached call, including terminal refusal. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations]

omit [PublicTypes] [PublicOperations] in
private theorem indexed_bound {source : alloc.vec.Vec Instruction} {index : Usize} {instruction : Instruction}
    (indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index = ok instruction) :
    index.val < source.val.length := by
  simp! only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq] at indexed
  cases found : source.val[index.val]? with
  | none => simp only [found] at indexed; contradiction
  | some instruction => exact (List.getElem?_eq_some_iff.mp found).choose

theorem Run.calls_bound {cancel : core.ops.function.FnMut C Unit Bool}
    {source : alloc.vec.Vec Instruction} {policy : InventoryPolicy}
    {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) (valid : ValidSource source.val) :
    history.length + refusalCost returned.2.2.2.2 ≤ match before.1 with
      | .Stop => 0
      | .Instruction index => source.val.length - index.val := by
  induction history with
  | @stopped before returned actual =>
    obtain ⟨halt⟩ := body_halt cancel source policy before returned actual
    cases halt with
    | completed selected => simp [Run.length, refusalCost, selected]
    | cancelled index selected => simp [Run.length, refusalCost, selected]
    | exhausted index selected empty => simp [Run.length, refusalCost, selected]
    | refused index instruction remaining simulation work error selected indexed called charged =>
      have inside := indexed_bound indexed
      simp only [Run.length, refusalCost, selected, Nat.zero_add]
      exact Nat.sub_pos_of_lt inside
  | @continued before middle returned actual rest ih =>
    obtain ⟨committed⟩ := body_commit cancel source policy before middle actual
    have inside := indexed_bound committed.indexed
    have forward := committed.forward valid
    simp only [Run.length, committed.selected]
    rw [Nat.add_right_comm]
    cases target : middle.1 with
    | Stop =>
      simp only [target] at ih
      have arithmetic (n i total : Nat) (h : i < total) (stopped : n ≤ 0) :
          n + 1 ≤ total - i := by omega
      exact arithmetic _ _ _ inside ih
    | Instruction next =>
      simp only [target, ValidTarget] at forward
      simp only [target] at ih
      have arithmetic (n i j total : Nat) (later : i < j) (inside : j < total)
          (bound : n ≤ total - j) : n + 1 ≤ total - i := by omega
      exact arithmetic _ _ _ _ forward.1 forward.2 ih

theorem Run.source_bound {cancel : core.ops.function.FnMut C Unit Bool}
    {source : alloc.vec.Vec Instruction} {policy : InventoryPolicy}
    {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) (valid : ValidSource source.val) :
    history.length ≤ match before.1 with
      | .Stop => 0
      | .Instruction index => source.val.length - index.val :=
  (Nat.le_add_right _ _).trans (history.calls_bound valid)

theorem execute_call_bound [ProgramOperations]
    {cancel : core.ops.function.FnMut C Unit Bool} {program : hybrid.program.Program}
    {simulation : Simulation} {policy : InventoryPolicy} {work : InventoryBudget}
    {credit : Fuel} {cancelled : C} {execution : Execution Unit} {returned : Simulation}
    {checks : InventoryBudget} {remaining : Fuel}
    (valid : ValidSource program.instructions.val)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    execution.steps.val.length + refusalCost execution.termination ≤ program.instructions.val.length ∧
    execution.steps.val.length + refusalCost execution.termination ≤ 256 := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨history⟩, same⟩
  · cases impossible
  · rcases value with ⟨owner, work, remainingFuel, steps, termination⟩
    simp only [finish, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨count, suffix, words, length⟩ := history.accounting
    have bound := history.calls_bound valid
    simp only [initial, receipts, cursor, alloc.vec.Vec.new, List.nil_append] at words
    simp only [initial, cursor] at bound
    have count_bound : history.length + refusalCost termination ≤ program.instructions.val.length := by
      split at bound
      · exact bound.trans (Nat.zero_le _)
      · exact bound.trans (Nat.sub_le _ _)
    rw [words, length]
    exact ⟨count_bound, count_bound.trans valid.1⟩

theorem execute_source_bound [ProgramOperations]
    {cancel : core.ops.function.FnMut C Unit Bool} {program : hybrid.program.Program}
    {simulation : Simulation} {policy : InventoryPolicy} {work : InventoryBudget}
    {credit : Fuel} {cancelled : C} {execution : Execution Unit} {returned : Simulation}
    {checks : InventoryBudget} {remaining : Fuel}
    (valid : ValidSource program.instructions.val)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    execution.steps.val.length ≤ program.instructions.val.length ∧ execution.steps.val.length ≤ 256 := by
  have bound := execute_call_bound valid actual
  exact ⟨(Nat.le_add_right _ _).trans bound.1, (Nat.le_add_right _ _).trans bound.2⟩

theorem admitted_execution_bound [ProgramOperations]
    (source : Slice Instruction) (program : hybrid.program.Program)
    (admission : hybrid.program.Program.new source = ok (.Ok program))
    {cancel : core.ops.function.FnMut C Unit Bool} {simulation : Simulation}
    {policy : InventoryPolicy} {work : InventoryBudget} {credit : Fuel} {cancelled : C}
    {execution : Execution Unit} {returned : Simulation} {checks : InventoryBudget} {remaining : Fuel}
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    execution.steps.val.length ≤ source.val.length ∧ execution.steps.val.length ≤ 256 := by
  obtain ⟨same, valid⟩ := admitted source program admission
  simpa only [same] using execute_source_bound valid actual

theorem admitted_call_bound [ProgramOperations]
    (source : Slice Instruction) (program : hybrid.program.Program)
    (admission : hybrid.program.Program.new source = ok (.Ok program))
    {cancel : core.ops.function.FnMut C Unit Bool} {simulation : Simulation}
    {policy : InventoryPolicy} {work : InventoryBudget} {credit : Fuel} {cancelled : C}
    {execution : Execution Unit} {returned : Simulation} {checks : InventoryBudget} {remaining : Fuel}
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    execution.steps.val.length + refusalCost execution.termination ≤ source.val.length ∧
    execution.steps.val.length + refusalCost execution.termination ≤ 256 := by
  obtain ⟨same, valid⟩ := admitted source program admission
  simpa only [same] using execute_call_bound valid actual

/-- The published prefix fits the capacity requested before the first checked call. -/
theorem receipt_reservation_bound [ProgramOperations]
    {cancel : core.ops.function.FnMut C Unit Bool} {program : hybrid.program.Program}
    {simulation : Simulation} {policy : InventoryPolicy} {work : InventoryBudget}
    {credit : Fuel} {cancelled : C} {execution : Execution Unit} {returned : Simulation}
    {checks : InventoryBudget} {remaining : Fuel}
    (valid : ValidSource program.instructions.val)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining)) :
    execution.steps.val.length ≤ (capacity program credit).val := by
  have source := (execute_source_bound valid actual).1
  have fuel := (execute_accounting execution returned checks remaining actual).1
  simp only [capacity, core.cmp.impls.OrdUsize.min_val, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  omega

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.Run.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.source_bound
/-- info: 'Navier.SourceProofs.Program.execute_source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_source_bound
/-- info: 'Navier.SourceProofs.Program.admitted_execution_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.admitted_execution_bound

/-- info: 'Navier.SourceProofs.Program.Run.calls_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Run.calls_bound

/-- info: 'Navier.SourceProofs.Program.execute_call_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.execute_call_bound

/-- info: 'Navier.SourceProofs.Program.admitted_call_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.admitted_call_bound

/-- info: 'Navier.SourceProofs.Program.receipt_reservation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.receipt_reservation_bound
