import Navier.Program.Step

/-! Administrative stops and ordinary checked refusals preserve distinct outcomes. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations]

inductive Halt (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy)
    (before : Cursor C) : Returned → Type where
  | completed (selected : before.1 = .Stop) :
      Halt source policy before (owner before, checks before, fuel before, receipts before, .Completed ())
  | cancelled (index : Usize) (selected : before.1 = .Instruction index) :
      Halt source policy before (owner before, checks before, fuel before, receipts before, .Cancelled index)
  | exhausted (index : Usize) (selected : before.1 = .Instruction index) (empty : fuel before = 0#usize) :
      Halt source policy before (owner before, checks before, fuel before, receipts before, .FuelExhausted index)
  | refused (index : Usize) (instruction : Instruction) (remaining : Usize)
      (simulation : Simulation) (work : InventoryBudget) (error : HybridError)
      (selected : before.1 = .Instruction index)
      (indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index = ok instruction)
      (called : Simulation.advance_until_checked (owner before) instruction.horizon policy (checks before) =
        ok (.Err error, simulation, work))
      (charged : remaining.val + 1 = (fuel before).val) :
      Halt source policy before (simulation, work, remaining, receipts before, .Refused index error)

theorem body_halt (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (before : Cursor C) (returned : Returned)
    (actual : body cancel source policy before = ok (.done returned)) :
    Nonempty (Halt source policy before returned) := by
  rw [body_source] at actual
  rcases before with ⟨target, gate, model, state, initial, tolerance, budget, work, remaining, cancelled, steps⟩
  cases target with
  | Stop =>
    simp! only [step, owner, Result.ok.injEq, ControlFlow.done.injEq] at actual
    subst returned
    exact ⟨.completed rfl⟩
  | Instruction index =>
    cases stopped : cancel.call_mut cancelled () with
    | fail error => simp! [step, stopped] at actual
    | div => simp! [step, stopped] at actual
    | ok pair =>
      rcases pair with ⟨stop, cancelled'⟩
      cases stop with
      | true =>
        simp! only [step, owner, stopped, bind_tc_ok, ↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq] at actual
        subst returned
        exact ⟨.cancelled index rfl⟩
      | false =>
        by_cases empty : remaining = 0#usize
        · simp! only [step, owner, stopped, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, empty,
            Result.ok.injEq, ControlFlow.done.injEq] at actual
          subst returned
          subst remaining
          exact ⟨.exhausted index rfl rfl⟩
        · obtain ⟨remaining', charged, amount⟩ :=
            WP.spec_imp_exists (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
          cases indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index with
          | fail error => simp! [step, stopped, empty, charged, indexed] at actual
          | div => simp! [step, stopped, empty, charged, indexed] at actual
          | ok instruction =>
            let simulation : Simulation := ⟨gate, model, state, initial, tolerance, budget⟩
            cases called : Simulation.advance_until_checked simulation instruction.horizon policy work with
            | fail error => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | div => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | ok result =>
              rcases result with ⟨decision, simulation', checks'⟩
              cases decision with
              | Err error =>
                simp! only [step, owner, stopped, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, empty,
                  charged, indexed, simulation, called, Result.ok.injEq, ControlFlow.done.injEq] at actual
                subst returned
                refine ⟨.refused index instruction remaining' simulation' checks' error rfl indexed called ?_⟩
                simp only [fuel]
                scalar_tac
              | Ok value =>
                rcases value with ⟨retired, receipt⟩
                cases pushed : alloc.vec.Vec.push steps
                    ⟨index, receipt, (select instruction.next receipt simulation' checks').2⟩ <;>
                  simp! [step, owner, stopped, empty, charged, indexed, simulation, called, pushed] at actual

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.Halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Halt
/-- info: 'Navier.SourceProofs.Program.body_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_halt
