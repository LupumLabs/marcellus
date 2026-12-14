import Navier.PublicExecution
import Navier.Observation

/-! Each control boundary retains the complete returned numerical and Petri owner. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations]

abbrev Cursor (C : Type) := Target × minerva.metis.petri.execution.PetriExecution Unit ×
  periodic.PeriodicTransport × State × F64 × MassTolerance × DelayBudget ×
  InventoryBudget × Usize × C × alloc.vec.Vec Step

abbrev Returned := Simulation × InventoryBudget × Usize × alloc.vec.Vec Step × Termination Unit

def cursor (target : Target) (owner : Simulation) (checks : InventoryBudget)
    (fuel : Usize) (cancel : C) (steps : alloc.vec.Vec Step) : Cursor C :=
  (target, owner.gate, owner.model, owner.state, owner.initial_inventory,
    owner.tolerance, owner.budget, checks, fuel, cancel, steps)

def owner : Cursor C → Simulation
  | (_, gate, model, state, initial_inventory, tolerance, budget, _, _, _, _) =>
    ⟨gate, model, state, initial_inventory, tolerance, budget⟩

def fuel : Cursor C → Usize
  | (_, _, _, _, _, _, _, _, remaining, _, _) => remaining

def receipts : Cursor C → alloc.vec.Vec Step
  | (_, _, _, _, _, _, _, _, _, _, steps) => steps

def select (next : Next) (receipt : InventoryAcceptance) (simulation : Simulation)
    (checks : InventoryBudget) : Target × Option Readout :=
  match next with
  | .Always target => (target, none)
  | .Observe observation yes no =>
    let value := Observation.readout observation receipt simulation.budget checks
    (if value then yes else no, some ⟨observation, value⟩)

def body (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) :
    Cursor C → Result (ControlFlow (Cursor C) Returned)
  | (target, gate, model, state, initial_inventory, tolerance, budget, checks,
      remaining, cancelled, steps) =>
    hybrid.program.Program.execute_loop.body cancel source policy target gate model
      state initial_inventory tolerance budget checks remaining cancelled steps

/-- The call remains the actual generated public checked call, including outer stops. -/
def step (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (current : Cursor C) :
    Result (ControlFlow (Cursor C) Returned) := do
  let (target, _, _, _, _, _, _, checks, remaining, cancelled, steps) := current
  let simulation := owner current
  match target with
  | .Stop => ok (.done (simulation, checks, remaining, steps, .Completed ()))
  | .Instruction index =>
    let (stop, cancelled') ← cancel.call_mut cancelled ()
    if stop then
      ok (.done (simulation, checks, remaining, steps, .Cancelled index))
    else if remaining = 0#usize then
      ok (.done (simulation, checks, remaining, steps, .FuelExhausted index))
    else
      let remaining' ← remaining - 1#usize
      let instruction ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index
      let (result, simulation', checks') ←
        Simulation.advance_until_checked simulation instruction.horizon policy checks
      match result with
      | .Err error => ok (.done (simulation', checks', remaining', steps, .Refused index error))
      | .Ok (_, receipt) =>
        let (target', readout) := select instruction.next receipt simulation' checks'
        let steps' ← alloc.vec.Vec.push steps ⟨index, receipt, readout⟩
        ok (.cont (cursor target' simulation' checks' remaining' cancelled' steps'))

theorem body_source (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (current : Cursor C) :
    body cancel source policy current = step cancel source policy current := by
  rcases current with ⟨target, gate, model, state, initial, tolerance, budget, checks, remaining, cancelled, steps⟩
  cases target with
  | Stop => rfl
  | Instruction index =>
    simp only [body, hybrid.program.Program.execute_loop.body, step, owner]
    congr 1
    funext stopped
    rcases stopped with ⟨stop, cancelled'⟩
    cases stop <;> simp! only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · congr 1
      funext remaining'
      congr 1
      funext instruction
      simp only [horizon.Horizon.value, bind_tc_ok]
      congr 1
      funext returned
      rcases returned with ⟨result, simulation', checks'⟩
      cases result with
      | Err _ => rfl
      | Ok value =>
        rcases value with ⟨retired, receipt⟩
        cases instruction.next with
        | Always next => rfl
        | Observe observation yes no =>
          simp! only [Simulation.delay_budget, Observation.read_source, bind_tc_ok, select]
          cases Observation.readout observation receipt simulation'.budget checks' <;> rfl

def checks : Cursor C → InventoryBudget
  | (_, _, _, _, _, _, _, work, _, _, _) => work

structure Committed (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy)
    (before after : Cursor C) where
  index : Usize
  instruction : Instruction
  retired : State
  receipt : InventoryAcceptance
  selected : before.1 = .Instruction index
  indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index = ok instruction
  called : Simulation.advance_until_checked (owner before) instruction.horizon policy (checks before) =
    ok (.Ok (retired, receipt), owner after, checks after)
  target : after.1 = (select instruction.next receipt (owner after) (checks after)).1
  published : (receipts after).val = (receipts before).val ++
    [⟨index, receipt, (select instruction.next receipt (owner after) (checks after)).2⟩]
  charged : (fuel after).val + 1 = (fuel before).val

theorem body_commit (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (before after : Cursor C)
    (actual : body cancel source policy before = ok (.cont after)) :
    Nonempty (Committed source policy before after) := by
  rw [body_source] at actual
  rcases before with ⟨target, gate, model, state, initial, tolerance, budget, checks, remaining, cancelled, steps⟩
  cases target with
  | Stop => simp! [step] at actual
  | Instruction index =>
    cases stopped : cancel.call_mut cancelled () with
    | fail error => simp! [step, stopped] at actual
    | div => simp! [step, stopped] at actual
    | ok pair =>
      rcases pair with ⟨stop, cancelled'⟩
      cases stop with
      | true => simp! [step, stopped] at actual
      | false =>
        by_cases empty : remaining = 0#usize
        · simp! [step, stopped, empty] at actual
        · obtain ⟨remaining', charged, amount⟩ :=
            WP.spec_imp_exists (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
          cases indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index with
          | fail error => simp! [step, stopped, empty, charged, indexed] at actual
          | div => simp! [step, stopped, empty, charged, indexed] at actual
          | ok instruction =>
            let simulation : Simulation := ⟨gate, model, state, initial, tolerance, budget⟩
            cases called : Simulation.advance_until_checked simulation instruction.horizon policy checks with
            | fail error => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | div => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | ok returned =>
              rcases returned with ⟨decision, simulation', checks'⟩
              cases decision with
              | Err error => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
              | Ok value =>
                rcases value with ⟨retired, receipt⟩
                let chosen := select instruction.next receipt simulation' checks'
                let retained : Step := ⟨index, receipt, chosen.2⟩
                cases pushed : alloc.vec.Vec.push steps retained with
                | fail error => simp! [step, owner, stopped, empty, charged, indexed, simulation, called,
                    chosen, retained, pushed] at actual
                | div => simp! [step, owner, stopped, empty, charged, indexed, simulation, called,
                    chosen, retained, pushed] at actual
                | ok appended =>
                  have words : appended.val = steps.val ++ [retained] := by
                    simp! only [alloc.vec.Vec.push] at pushed
                    split at pushed
                    · cases pushed; simp
                    · contradiction
                  simp! only [step, owner, stopped, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, empty,
                    charged, indexed, simulation, called, chosen, retained, pushed,
                    Result.ok.injEq, ControlFlow.cont.injEq] at actual
                  subst after
                  refine ⟨⟨index, instruction, retired, receipt, rfl, indexed, called, rfl, words, ?_⟩⟩
                  simp only [fuel, cursor]
                  scalar_tac

def refusalCost : Termination Unit → Nat
  | .Refused _ _ => 1
  | _ => 0

theorem body_stopped (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (before : Cursor C)
    (returned : Returned) (actual : body cancel source policy before = ok (.done returned)) :
    returned.2.2.1.val + refusalCost returned.2.2.2.2 = (fuel before).val ∧
    returned.2.2.2.1 = receipts before ∧
    returned.1.gate = (owner before).gate ∧ returned.1.model = (owner before).model ∧
    returned.1.initial_inventory = (owner before).initial_inventory ∧
    returned.1.tolerance = (owner before).tolerance := by
  rw [body_source] at actual
  rcases before with ⟨target, gate, model, state, initial, tolerance, budget, checks, remaining, cancelled, steps⟩
  cases target with
  | Stop =>
    simp! only [step, Result.ok.injEq, ControlFlow.done.injEq] at actual
    subst returned
    simp! [fuel, receipts, owner, refusalCost]
  | Instruction index =>
    cases stopped : cancel.call_mut cancelled () with
    | fail error => simp! [step, stopped] at actual
    | div => simp! [step, stopped] at actual
    | ok pair =>
      rcases pair with ⟨stop, cancelled'⟩
      cases stop with
      | true =>
        simp! only [step, stopped, bind_tc_ok, ↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq] at actual
        subst returned
        simp! [fuel, receipts, owner, refusalCost]
      | false =>
        by_cases empty : remaining = 0#usize
        · simp! only [step, stopped, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, empty,
            Result.ok.injEq, ControlFlow.done.injEq] at actual
          subst returned
          simp! [fuel, receipts, owner, refusalCost, empty]
        · obtain ⟨remaining', charged, amount⟩ :=
            WP.spec_imp_exists (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
          cases indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instruction) source index with
          | fail error => simp! [step, stopped, empty, charged, indexed] at actual
          | div => simp! [step, stopped, empty, charged, indexed] at actual
          | ok instruction =>
            let simulation : Simulation := ⟨gate, model, state, initial, tolerance, budget⟩
            cases called : Simulation.advance_until_checked simulation instruction.horizon policy checks with
            | fail error => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | div => simp! [step, owner, stopped, empty, charged, indexed, simulation, called] at actual
            | ok reply =>
              rcases reply with ⟨decision, simulation', checks'⟩
              cases decision with
              | Err error =>
                have frame := PublicExecution.returned_frame simulation instruction.horizon policy checks
                  (.Err error, simulation', checks') called
                simp! only [step, owner, stopped, empty, charged, indexed, simulation, called,
                  bind_tc_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq] at actual
                subst returned
                refine ⟨?_, rfl, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩
                simp only [refusalCost, fuel]
                scalar_tac
              | Ok value =>
                rcases value with ⟨retired, receipt⟩
                let chosen := select instruction.next receipt simulation' checks'
                let retained : Step := ⟨index, receipt, chosen.2⟩
                cases pushed : alloc.vec.Vec.push steps retained <;>
                  simp! [step, owner, stopped, empty, charged, indexed, simulation, called,
                    chosen, retained, pushed] at actual

theorem body_continued (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) (before after : Cursor C)
    (actual : body cancel source policy before = ok (.cont after)) :
    (fuel after).val + 1 = (fuel before).val ∧
    (owner after).gate = (owner before).gate ∧
    (owner after).model = (owner before).model ∧
    (owner after).initial_inventory = (owner before).initial_inventory ∧
    (owner after).tolerance = (owner before).tolerance := by
  obtain ⟨committed⟩ := body_commit cancel source policy before after actual
  exact ⟨committed.charged, PublicExecution.returned_frame _ _ _ _ _ committed.called⟩

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.Cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Cursor
/-- info: 'Navier.SourceProofs.Program.Returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Returned
/-- info: 'Navier.SourceProofs.Program.cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.cursor
/-- info: 'Navier.SourceProofs.Program.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.owner
/-- info: 'Navier.SourceProofs.Program.fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.fuel
/-- info: 'Navier.SourceProofs.Program.receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.receipts
/-- info: 'Navier.SourceProofs.Program.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.select
/-- info: 'Navier.SourceProofs.Program.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body
/-- info: 'Navier.SourceProofs.Program.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.step
/-- info: 'Navier.SourceProofs.Program.body_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_source
/-- info: 'Navier.SourceProofs.Program.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.checks
/-- info: 'Navier.SourceProofs.Program.Committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Committed
/-- info: 'Navier.SourceProofs.Program.body_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_commit
/-- info: 'Navier.SourceProofs.Program.refusalCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.refusalCost
/-- info: 'Navier.SourceProofs.Program.body_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_stopped
/-- info: 'Navier.SourceProofs.Program.body_continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.body_continued
