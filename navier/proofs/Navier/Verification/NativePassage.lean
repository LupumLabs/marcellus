import Navier.Verification.ProgramPassage
import Navier.Verification.ProgramDispatch

/-! Actual owned receiver calls compose with the completed sender and checked history. -/

namespace Navier.Verification.NativePassage

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program
open Navier.SourceProofs.Program
open Navier.Verification.ProgramPassage
open MinervaOrder.Spine

variable [PublicTypes] [PublicOperations]

/-- The archived sender supplies the receiver's actual resource input. -/
def payloadOwner (value : Returned) : Owner :=
  ⟨value.1, value.2.1, ⟨value.2.2.1⟩⟩

inductive ReceiverState (R : Type) where
  | ready (input : Returned)
  | returned (value : R) (owner : Owner)

inductive Invocation (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner))
    (receive : D) : ReceiverState R → R × Owner → ReceiverState R → Prop where
  | called (input : Returned) (value : R) (returned : Owner)
      (actual : receiver.call_once receive (payloadOwner input, alloc.vec.Vec.deref input.2.2.2.1) =
        ok (value, returned)) :
      Invocation receiver receive (.ready input) (value, returned) (.returned value returned)

def receiverSystem (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner))
    (receive : D) : LTS (ReceiverState R) (R × Owner) := ⟨Invocation receiver receive⟩

def evaluate (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner))
    (receive : D) : ReceiverState R → Result (R × Owner)
  | .ready input => receiver.call_once receive (payloadOwner input, alloc.vec.Vec.deref input.2.2.2.1)
  | .returned value owner => ok (value, owner)

variable (cancel : core.ops.function.FnMut C Unit Bool)
  (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner)) (receive : D)
  (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy)

def passage := composed (cancel := cancel) (source := source) (policy := policy)
  (receiverSystem receiver receive) ReceiverState.ready

omit [PublicOperations] in
theorem receiver_reaches_iff (input : Returned) (value : R) (returned : Owner) :
    (receiverSystem receiver receive).Reach (.ready input) (.returned value returned) ↔
      receiver.call_once receive (payloadOwner input, alloc.vec.Vec.deref input.2.2.2.1) =
        ok (value, returned) := by
  constructor
  · intro reached
    have preserved : ∀ {a b : ReceiverState R}, (receiverSystem receiver receive).Reach a b →
        evaluate receiver receive a = evaluate receiver receive b := by
      intro a b history
      induction history with
      | refl => rfl
      | tail _ movement ih =>
        obtain ⟨event, transition⟩ := movement
        cases transition with
        | called input output owner actual => exact ih.trans actual
    exact preserved reached
  · intro actual
    exact LTS.Reach.single (.called input value returned actual)

omit [PublicOperations] in
theorem receiver_no_return (input : Returned)
    (absent : ∀ value owner,
      receiver.call_once receive (payloadOwner input, alloc.vec.Vec.deref input.2.2.2.1) ≠ ok (value, owner)) :
    ∀ value owner, ¬(receiverSystem receiver receive).Reach (.ready input) (.returned value owner) := by
  intro value owner reached
  exact absent value owner ((receiver_reaches_iff receiver receive input value owner).mp reached)

/-- Every downstream return factors through the source run and this receiver call. -/
theorem downstream_return_iff (before : Cursor C) (sender payload : Returned)
    (value : R) (returned : Owner) :
    (passage cancel receiver receive source policy).Reach (.upstream (.running before))
      (.downstream (.returned sender) payload (.returned value returned)) ↔
    run cancel source policy before = ok sender ∧ sender.2.2.2.2 = .Completed () ∧
      sender = payload ∧ receiver.call_once receive
        (payloadOwner payload, alloc.vec.Vec.deref payload.2.2.2.1) = ok (value, returned) := by
  rw [passage, downstream_iff, receiver_reaches_iff]

theorem lift_sender_path {before after : ProtocolState C} {word : List Event}
    (path : (protocol cancel source policy).Path word before after) :
    (passage cancel receiver receive source policy).Path
      (word.map Minerva.Process.Passage.Label.upstream) (.upstream before) (.upstream after) := by
  induction path with
  | nil _ => exact .nil _
  | cons transition _ ih => exact .cons (.upstream transition) ih

theorem rejected_return (value : Returned) (rejected : value.2.2.2.2 ≠ .Completed ()) :
    (passage cancel receiver receive source policy).Terminal (.upstream (.returned value)) :=
  rejected_terminal (receiverSystem receiver receive) ReceiverState.ready value rejected

variable [ProgramOperations]

private theorem execution_iff (program : hybrid.program.Program) (start : Owner) (cancelled : C)
    (execution : Execution Unit) (middle : Owner) :
    hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok execution, middle.simulation, middle.checks, middle.fuel) ↔
    ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Ok ()) ∧
      run cancel program.instructions policy
        (initial program start.simulation start.checks start.fuel cancelled) =
        ok (middle.simulation, middle.checks, middle.fuel.remaining, execution.steps, execution.termination) := by
  constructor
  · intro actual
    rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨reserved, value, ⟨history⟩, same⟩
    · cases impossible
    · rcases value with ⟨owner, work, remaining, steps, termination⟩
      rcases execution with ⟨published, reason⟩
      rcases middle with ⟨simulation, checks, ⟨fuel⟩⟩
      simp only [finish, Prod.mk.injEq, core.result.Result.Ok.injEq,
        hybrid.program.Execution.mk.injEq, hybrid.program.Fuel.mk.injEq] at same
      rcases same with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨reserved, history.erases⟩
  · rintro ⟨reserved, actual⟩
    obtain ⟨history⟩ := of_return _ _ actual
    exact execute_of_run _ reserved history

/-- info: '_private.Navier.Verification.NativePassage.0.Navier.Verification.NativePassage.execution_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms execution_iff

/-- Outer receiver failure and divergence carry no returned owner. -/
theorem public_handoff_outcome (program : hybrid.program.Program) (start middle : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (outcome : Result (R × Owner))
    (executed : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel))
    (called : receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = outcome) :
    (passage cancel receiver receive program.instructions policy).Reach
      (.upstream (.running (initial program start.simulation start.checks start.fuel cancelled)))
      (.downstream (.returned (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))
        (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ())
        (.ready (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))) ∧
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive = (do
      let (value, returned) ← outcome
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) := by
  refine ⟨?_, ?_⟩
  · exact public_completed_handoff (receiverSystem receiver receive) ReceiverState.ready
      program start.simulation start.checks start.fuel cancelled ⟨steps, .Completed ()⟩
      middle.simulation middle.checks middle.fuel executed rfl
  · rw [Navier.SourceProofs.Program.Dispatch.completed_call cancel receiver program start policy cancelled receive
      steps middle executed, called]

/-- Reservation is explicit because the passage protocol starts at the loop. -/
theorem public_dispatch_iff (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (value : R) (returned : Owner) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩ ↔
    ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Ok ()) ∧
      ∃ middle : Owner,
        (passage cancel receiver receive program.instructions policy).Reach
          (.upstream (.running (initial program start.simulation start.checks start.fuel cancelled)))
          (.downstream (.returned (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))
            (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ())
            (.returned value returned)) := by
  constructor
  · intro actual
    obtain ⟨middle, executed, called⟩ :=
      (Navier.SourceProofs.Program.Dispatch.completed_iff cancel receiver program start policy cancelled receive steps value returned).mp actual
    obtain ⟨reserved, history⟩ := (execution_iff cancel policy program start cancelled _ middle).mp executed
    refine ⟨reserved, middle, (downstream_return_iff cancel receiver receive program.instructions policy _ _ _ _ _).mpr ?_⟩
    exact ⟨history, rfl, rfl, called⟩
  · rintro ⟨reserved, middle, reached⟩
    obtain ⟨history, _, _, called⟩ :=
      (downstream_return_iff cancel receiver receive program.instructions policy _ _ _ _ _).mp reached
    have executed := (execution_iff cancel policy program start cancelled ⟨steps, .Completed ()⟩ middle).mpr ⟨reserved, history⟩
    exact (Navier.SourceProofs.Program.Dispatch.completed_iff cancel receiver program start policy cancelled receive steps value returned).mpr
      ⟨middle, executed, called⟩

/-- The trace publishes the exact sender receipts, completion, handoff and receiver return. -/
theorem public_dispatch_trace (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (value : R) (returned : Owner)
    (actual : hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) :
    ∃ middle : Owner,
      hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel) ∧
      receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = ok (value, returned) ∧
      (passage cancel receiver receive program.instructions policy).Path
        (((steps.val.map Event.committed ++ [Event.stopped (.Completed ())]).map
          Minerva.Process.Passage.Label.upstream) ++ [.handoff, .downstream (value, returned)])
        (.upstream (.running (initial program start.simulation start.checks start.fuel cancelled)))
        (.downstream (.returned (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))
          (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ())
          (.returned value returned)) := by
  obtain ⟨middle, executed, called⟩ :=
    (Navier.SourceProofs.Program.Dispatch.completed_iff cancel receiver program start policy cancelled receive steps value returned).mp actual
  obtain ⟨_, runReturned⟩ := (execution_iff cancel policy program start cancelled _ middle).mp executed
  obtain ⟨history⟩ := of_return _ _ runReturned
  obtain ⟨word, trace, published, _⟩ := run_trace history
  simp only [initial, receipts, cursor, alloc.vec.Vec.new, List.nil_append] at published
  subst word
  refine ⟨middle, executed, called, ?_⟩
  apply (lift_sender_path cancel receiver receive program.instructions policy trace).append
  exact .cons (.handoff (returned_terminal _) rfl)
    (.cons (.downstream (.called _ value returned called)) (.nil _))

theorem public_checked_passage (program : hybrid.program.Program) (start : Owner)
    (admitted : Navier.SourceProofs.Policy.AdmittedPolicy)
    (cancelled : C) (steps : alloc.vec.Vec Step) (value : R) (returned : Owner)
    (actual : hybrid.program.Program.execute_then cancel receiver program start admitted.val cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) :
    ∃ middle : Owner,
      hybrid.program.Program.execute cancel program start.simulation admitted.val start.checks start.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel) ∧
      receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = ok (value, returned) ∧
      middle.fuel.remaining.val + steps.val.length = start.fuel.remaining.val ∧
      (passage cancel receiver receive program.instructions admitted.val).Path
        (((steps.val.map Event.committed ++ [Event.stopped (.Completed ())]).map
          Minerva.Process.Passage.Label.upstream) ++ [.handoff, .downstream (value, returned)])
        (.upstream (.running (initial program start.simulation start.checks start.fuel cancelled)))
        (.downstream (.returned (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()))
          (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ())
          (.returned value returned)) ∧
      ∃ checked : Navier.Verification.CheckedHistory.Execution
          Navier.SourceProofs.PublicExecution.Preflight Navier.SourceProofs.PublicExecution.Build
          start.simulation.model.cells admitted
          (Navier.Verification.PublicReturn.project (start.simulation, start.checks))
          (Navier.Verification.PublicReturn.project (middle.simulation, middle.checks)),
        steps.val.map Step.receipt = checked.values.map Prod.snd ∧
        Navier.Verification.ProgramHistory.stoppedError checked = none ∧
        Nonempty (Navier.Verification.ProgramHistory.Aligned program.instructions start.simulation.model.cells admitted
          (initial program start.simulation start.checks start.fuel cancelled)
          (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()) checked) := by
  obtain ⟨middle, executed, called, trace⟩ :=
    public_dispatch_trace cancel receiver receive admitted.val program start cancelled steps value returned actual
  have accounting := execute_accounting _ _ _ _ executed
  obtain ⟨checked, published, noRefusal, aligned⟩ := Navier.Verification.ProgramHistory.execute_history
    program start.simulation start.checks start.fuel cancelled _ _ _ _ executed
  refine ⟨middle, executed, called, ?_, trace, checked, published, noRefusal, aligned⟩
  simpa only [refusalCost, Nat.add_zero] using accounting.1

/-- A successful loop path cannot authorize dispatch when reservation was refused. -/
theorem allocation_precludes_completion (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (value : R) (returned : Owner)
    (error : alloc.collections.TryReserveError)
    (refused : ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Err error)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive ≠
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩ := by
  rw [Navier.SourceProofs.Program.Dispatch.allocation_return receiver receive error refused]
  intro impossible
  cases impossible

/-- Only these sender outcomes terminate without authorizing a receiver. -/
inductive Stop where
  | cancelled (next : Usize)
  | exhausted (next : Usize)
  | refused (instruction : Usize) (error : HybridError)

def Stop.termination (reason : Stop) : Termination R :=
  match reason with
  | .cancelled next => .Cancelled next
  | .exhausted next => .FuelExhausted next
  | .refused instruction error => .Refused instruction error

/-- A stopped dispatch retains the sender's exact result, independently of its receiver. -/
theorem stopped_execution_iff (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (reason : Stop) (returned : Owner) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, reason.termination⟩, returned⟩ ↔
    hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, reason.termination⟩, returned.simulation, returned.checks, returned.fuel) := by
  cases returned
  unfold hybrid.program.Program.execute_then
  cases actual : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled with
  | fail error => simp
  | div => simp
  | ok result =>
    rcases result with ⟨decision, simulation, checks, fuel⟩
    cases decision with
    | Err error => simp
    | Ok execution =>
      rcases execution with ⟨published, termination⟩
      cases termination with
      | Cancelled next => cases reason <;> simp [Stop.termination]
      | FuelExhausted next => cases reason <;> simp [Stop.termination]
      | Refused index error => cases reason <;> simp [Stop.termination]
      | Completed trivial =>
        cases trivial
        cases called : receiver.call_once receive (⟨simulation, checks, fuel⟩, alloc.vec.Vec.deref published) with
        | fail error => cases reason <;> simp [Stop.termination, called]
        | div => cases reason <;> simp [Stop.termination, called]
        | ok result =>
          rcases result with ⟨output, owner⟩
          cases reason <;> simp [Stop.termination, called]

/-- Administrative stops and refusal publish their prefix without a handoff. -/
theorem public_stopped_trace (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (steps : alloc.vec.Vec Step) (reason : Stop) (returned : Owner)
    (actual : hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, reason.termination⟩, returned⟩) :
    ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Ok ()) ∧
    hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, reason.termination⟩, returned.simulation, returned.checks, returned.fuel) ∧
    (passage cancel receiver receive program.instructions policy).Path
      ((steps.val.map Event.committed ++ [Event.stopped reason.termination]).map
        Minerva.Process.Passage.Label.upstream)
      (.upstream (.running (initial program start.simulation start.checks start.fuel cancelled)))
      (.upstream (.returned (returned.simulation, returned.checks, returned.fuel.remaining, steps, reason.termination))) ∧
    (passage cancel receiver receive program.instructions policy).Terminal
      (.upstream (.returned (returned.simulation, returned.checks, returned.fuel.remaining, steps, reason.termination))) := by
  have executed := (stopped_execution_iff cancel receiver receive policy program start cancelled steps reason returned).mp actual
  obtain ⟨reserved, runReturned⟩ := (execution_iff cancel policy program start cancelled _ returned).mp executed
  obtain ⟨history⟩ := of_return _ _ runReturned
  obtain ⟨word, trace, published, _⟩ := run_trace history
  simp only [initial, receipts, cursor, alloc.vec.Vec.new, List.nil_append] at published
  subst word
  refine ⟨reserved, executed, lift_sender_path cancel receiver receive program.instructions policy trace, ?_⟩
  apply rejected_return
  cases reason <;> simp [Stop.termination]

/-- The refusal attempt is charged separately from the committed receipt prefix. -/
theorem public_stopped_history (program : hybrid.program.Program) (start : Owner)
    (admitted : Navier.SourceProofs.Policy.AdmittedPolicy)
    (cancelled : C) (steps : alloc.vec.Vec Step) (reason : Stop) (returned : Owner)
    (actual : hybrid.program.Program.execute_then cancel receiver program start admitted.val cancelled receive =
      ok ⟨.Ok ⟨steps, reason.termination⟩, returned⟩) :
    returned.fuel.remaining.val + steps.val.length + refusalCost reason.termination = start.fuel.remaining.val ∧
    ∃ checked : Navier.Verification.CheckedHistory.Execution
        Navier.SourceProofs.PublicExecution.Preflight Navier.SourceProofs.PublicExecution.Build
        start.simulation.model.cells admitted
        (Navier.Verification.PublicReturn.project (start.simulation, start.checks))
        (Navier.Verification.PublicReturn.project (returned.simulation, returned.checks)),
      steps.val.map Step.receipt = checked.values.map Prod.snd ∧
      Navier.Verification.ProgramHistory.stoppedError checked =
        Navier.Verification.ProgramHistory.refusal reason.termination ∧
      Nonempty (Navier.Verification.ProgramHistory.Aligned program.instructions start.simulation.model.cells admitted
        (initial program start.simulation start.checks start.fuel cancelled)
        (returned.simulation, returned.checks, returned.fuel.remaining, steps, reason.termination) checked) := by
  have executed := (stopped_execution_iff cancel receiver receive admitted.val program start cancelled steps reason returned).mp actual
  exact ⟨(execute_accounting _ _ _ _ executed).1,
    Navier.Verification.ProgramHistory.execute_history program start.simulation start.checks start.fuel cancelled _ _ _ _ executed⟩

/-- Allocation refusal is an admission result, with the original owner intact. -/
theorem public_allocation_iff (program : hybrid.program.Program) (start : Owner)
    (cancelled : C) (error : alloc.collections.TryReserveError) (returned : Owner) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Err error, returned⟩ ↔
    ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Err error) ∧
      returned = start := by
  constructor
  · intro actual
    have upstream : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
        ok (.Err error, returned.simulation, returned.checks, returned.fuel) := by
      unfold hybrid.program.Program.execute_then at actual
      cases executed : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled with
      | fail failure => simp [executed] at actual
      | div => simp [executed] at actual
      | ok result =>
        rcases result with ⟨decision, simulation, checks, fuel⟩
        cases decision with
        | Err failed =>
          simp only [executed, bind_tc_ok] at actual
          obtain ⟨rfl, rfl⟩ := actual
          rfl
        | Ok execution =>
          rcases execution with ⟨steps, reason⟩
          cases reason with
          | Cancelled next => simp [executed] at actual
          | FuelExhausted next => simp [executed] at actual
          | Refused index failure => simp [executed] at actual
          | Completed trivial =>
            cases trivial
            cases called : receiver.call_once receive (⟨simulation, checks, fuel⟩, alloc.vec.Vec.deref steps) with
            | fail failure => simp [executed, called] at actual
            | div => simp [executed, called] at actual
            | ok result =>
              rcases result with ⟨output, owner⟩
              simp [executed, called] at actual
    rcases execute_returned _ upstream with ⟨failed, reserved, same⟩ | ⟨_, value, _, impossible⟩
    · cases returned
      cases start
      simp only [Prod.mk.injEq] at same
      rcases same with ⟨_, rfl, rfl, rfl⟩
      exact ⟨by simpa using reserved, rfl⟩
    · cases impossible
  · rintro ⟨reserved, rfl⟩
    exact Navier.SourceProofs.Program.Dispatch.allocation_return receiver receive error reserved

end Navier.Verification.NativePassage

/-- info: 'Navier.Verification.NativePassage.payloadOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.payloadOwner
/-- info: 'Navier.Verification.NativePassage.ReceiverState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.ReceiverState
/-- info: 'Navier.Verification.NativePassage.Invocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.Invocation
/-- info: 'Navier.Verification.NativePassage.receiverSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.receiverSystem
/-- info: 'Navier.Verification.NativePassage.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.evaluate
/-- info: 'Navier.Verification.NativePassage.passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.passage
/-- info: 'Navier.Verification.NativePassage.receiver_reaches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.receiver_reaches_iff
/-- info: 'Navier.Verification.NativePassage.downstream_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.downstream_return_iff
/-- info: 'Navier.Verification.NativePassage.lift_sender_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.lift_sender_path
/-- info: 'Navier.Verification.NativePassage.rejected_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.rejected_return
/-- info: 'Navier.Verification.NativePassage.public_dispatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_dispatch_iff
/-- info: 'Navier.Verification.NativePassage.public_dispatch_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_dispatch_trace
/-- info: 'Navier.Verification.NativePassage.public_checked_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_checked_passage
/-- info: 'Navier.Verification.NativePassage.allocation_precludes_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.allocation_precludes_completion
/-- info: 'Navier.Verification.NativePassage.Stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.Stop
/-- info: 'Navier.Verification.NativePassage.Stop.termination' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.Stop.termination
/-- info: 'Navier.Verification.NativePassage.stopped_execution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.stopped_execution_iff
/-- info: 'Navier.Verification.NativePassage.public_stopped_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_stopped_trace
/-- info: 'Navier.Verification.NativePassage.public_stopped_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_stopped_history
/-- info: 'Navier.Verification.NativePassage.public_allocation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_allocation_iff

/-- info: 'Navier.Verification.NativePassage.receiver_no_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.receiver_no_return
/-- info: 'Navier.Verification.NativePassage.public_handoff_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.NativePassage.public_handoff_outcome
