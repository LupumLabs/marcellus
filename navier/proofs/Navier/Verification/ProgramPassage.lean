import Navier.Verification.ProgramHistory
import Minerva.Process.Passage.Basic

/-! Completed generated program returns supply accepted Minerva passage payloads. -/
namespace Navier.Verification.ProgramPassage

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program
open Navier.SourceProofs.Program
open MinervaOrder.Spine

variable [PublicTypes] [PublicOperations]

inductive ProtocolState (C : Type) where
  | running (current : Cursor C)
  | returned (value : Returned)

inductive Event where
  | committed (value : Step)
  | stopped (reason : Termination Unit)

inductive Transition (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) :
    ProtocolState C → Event → ProtocolState C → Prop where
  | continued {before after : Cursor C} {receipt : Step}
      (actual : body cancel source policy before = ok (.cont after))
      (published : (receipts after).val = (receipts before).val ++ [receipt]) :
      Transition cancel source policy (.running before) (.committed receipt) (.running after)
  | stopped {before : Cursor C} {value : Returned}
      (actual : body cancel source policy before = ok (.done value)) :
      Transition cancel source policy (.running before) (.stopped value.2.2.2.2) (.returned value)

def protocol (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) :
    LTS (ProtocolState C) Event := ⟨Transition cancel source policy⟩

variable {cancel : core.ops.function.FnMut C Unit Bool}
  {source : alloc.vec.Vec Instruction} {policy : InventoryPolicy}

theorem run_reaches {before : Cursor C} {value : Returned}
    (history : Run cancel source policy before value) :
    (protocol cancel source policy).Reach (.running before) (.returned value) := by
  induction history with
  | stopped actual => exact LTS.Reach.single (.stopped actual)
  | continued actual rest ih =>
    obtain ⟨committed⟩ := body_commit cancel source policy _ _ actual
    exact ih.head (.continued actual committed.published)

theorem path_labels {word : List Step} {before after : Cursor C}
    (path : (system cancel source policy).Path word before after) :
    (protocol cancel source policy).Path (word.map Event.committed) (.running before) (.running after) := by
  induction path with
  | nil _ => exact .nil _
  | cons transition rest ih => exact .cons (.continued transition.1 transition.2) ih

theorem run_trace {before : Cursor C} {value : Returned}
    (history : Run cancel source policy before value) :
    ∃ word : List Step,
      (protocol cancel source policy).Path
        (word.map Event.committed ++ [.stopped value.2.2.2.2]) (.running before) (.returned value) ∧
      value.2.2.2.1.val = (receipts before).val ++ word ∧ word.length = history.length := by
  obtain ⟨word, last, path, stopped, count⟩ := history.path
  refine ⟨word, (path_labels path).append (.cons (.stopped stopped) (.nil _)), ?_, count⟩
  rw [(body_stopped cancel source policy last value stopped).2.1]
  exact path_receipts path

def evaluate (cancel : core.ops.function.FnMut C Unit Bool)
    (source : alloc.vec.Vec Instruction) (policy : InventoryPolicy) :
    ProtocolState C → Result Returned
  | .running before => run cancel source policy before
  | .returned value => ok value

theorem transition_evaluation {before after : ProtocolState C} {event : Event}
    (transition : (protocol cancel source policy).step before event after) :
    evaluate cancel source policy before = evaluate cancel source policy after := by
  cases transition with
  | continued actual _ => simp only [evaluate]; rw [run, loop, actual]; rfl
  | stopped actual => simp only [evaluate]; rw [run, loop, actual]

theorem reaches_iff_return {before : Cursor C} {value : Returned} :
    (protocol cancel source policy).Reach (.running before) (.returned value) ↔
      run cancel source policy before = ok value := by
  constructor
  · intro reached
    have preserved : ∀ {a b : ProtocolState C}, (protocol cancel source policy).Reach a b →
        evaluate cancel source policy a = evaluate cancel source policy b := by
      intro a b h
      induction h with
      | refl => rfl
      | tail _ movement ih =>
        obtain ⟨event, transition⟩ := movement
        exact ih.trans (transition_evaluation transition)
    exact preserved reached
  · intro actual
    obtain ⟨history⟩ := of_return _ _ actual
    exact run_reaches history

/-- The payload includes the actual owner, checker credit, fuel, and complete receipt prefix. -/
def accept : ProtocolState C → Option Returned
  | .running _ => none
  | .returned value => match value.2.2.2.2 with
    | .Completed () => some value
    | _ => none

theorem returned_terminal (value : Returned) :
    (protocol cancel source policy).Terminal (.returned value) := by
  intro event after transition
  cases transition

omit [PublicOperations] in
theorem accepts_iff (value payload : Returned) :
    accept (C := C) (.returned value) = some payload ↔
      value.2.2.2.2 = .Completed () ∧ value = payload := by
  unfold accept
  cases reason : value.2.2.2.2 <;> simp [reason]

variable {R B : Type} (receiver : LTS R B) (receive : Returned → R)

def composed := Minerva.Process.Passage.system (protocol cancel source policy)
  receiver accept receive

theorem rejected_terminal (value : Returned) (rejected : value.2.2.2.2 ≠ .Completed ()) :
    (composed (cancel := cancel) (source := source) (policy := policy) receiver receive).Terminal
      (.upstream (.returned value)) := by
  apply (Minerva.Process.Passage.upstream_terminal_iff _).mpr
  refine ⟨returned_terminal value, ?_⟩
  unfold accept
  cases reason : value.2.2.2.2 <;> simp_all

theorem completed_handoff (value : Returned) (completed : value.2.2.2.2 = .Completed ()) :
    (composed (cancel := cancel) (source := source) (policy := policy) receiver receive).step
      (.upstream (.returned value)) .handoff
      (.downstream (.returned value) value (receive value)) := by
  exact .handoff (returned_terminal value) ((accepts_iff value value).mpr ⟨completed, rfl⟩)

theorem downstream_iff {before : Cursor C} {value payload : Returned} {target : R} :
    (composed (cancel := cancel) (source := source) (policy := policy) receiver receive).Reach
      (.upstream (.running before)) (.downstream (.returned value) payload target) ↔
    run cancel source policy before = ok value ∧ value.2.2.2.2 = .Completed () ∧
      value = payload ∧ receiver.Reach (receive payload) target := by
  rw [composed, Minerva.Process.Passage.reach_downstream_iff,
    reaches_iff_return, accepts_iff]
  constructor
  · rintro ⟨actual, _, ⟨completed, same⟩, rest⟩
    exact ⟨actual, completed, same, rest⟩
  · rintro ⟨actual, completed, same, rest⟩
    exact ⟨actual, returned_terminal value, ⟨completed, same⟩, rest⟩

theorem retained_sender {sender other : ProtocolState C} {payload replacement : Returned}
    {before after : R}
    (reached : (composed (cancel := cancel) (source := source) (policy := policy) receiver receive).Reach
      (.downstream sender payload before) (.downstream other replacement after)) :
    sender = other ∧ payload = replacement :=
  Minerva.Process.Passage.downstream_reach_retains reached

theorem public_completed_handoff [ProgramOperations]
    (program : hybrid.program.Program) (simulation : Simulation) (work : InventoryBudget)
    (credit : Fuel) (cancelled : C) (execution : Execution Unit) (returned : Simulation)
    (checks : InventoryBudget) (remaining : Fuel)
    (actual : hybrid.program.Program.execute cancel program simulation policy work credit cancelled =
      ok (.Ok execution, returned, checks, remaining))
    (completed : execution.termination = .Completed ()) :
    (composed (cancel := cancel) (source := program.instructions) (policy := policy) receiver receive).Reach
      (.upstream (.running (initial program simulation work credit cancelled)))
      (.downstream (.returned (returned, checks, remaining.remaining, execution.steps, execution.termination))
        (returned, checks, remaining.remaining, execution.steps, execution.termination)
        (receive (returned, checks, remaining.remaining, execution.steps, execution.termination))) := by
  rcases execute_returned _ actual with ⟨error, _, impossible⟩ | ⟨_, value, ⟨history⟩, same⟩
  · cases impossible
  · rcases value with ⟨owner, work, remainingFuel, steps, termination⟩
    simp only [finish, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, rfl, rfl, rfl⟩
    exact (downstream_iff receiver receive).mpr ⟨history.erases, completed, rfl, .refl _ _⟩

end Navier.Verification.ProgramPassage

/-- info: 'Navier.Verification.ProgramPassage.ProtocolState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.ProtocolState
/-- info: 'Navier.Verification.ProgramPassage.Event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.Event
/-- info: 'Navier.Verification.ProgramPassage.Transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.Transition
/-- info: 'Navier.Verification.ProgramPassage.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.protocol
/-- info: 'Navier.Verification.ProgramPassage.run_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.run_reaches
/-- info: 'Navier.Verification.ProgramPassage.path_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.path_labels
/-- info: 'Navier.Verification.ProgramPassage.run_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.run_trace
/-- info: 'Navier.Verification.ProgramPassage.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.evaluate
/-- info: 'Navier.Verification.ProgramPassage.transition_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.transition_evaluation
/-- info: 'Navier.Verification.ProgramPassage.reaches_iff_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.reaches_iff_return
/-- info: 'Navier.Verification.ProgramPassage.accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.accept
/-- info: 'Navier.Verification.ProgramPassage.returned_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.returned_terminal
/-- info: 'Navier.Verification.ProgramPassage.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.accepts_iff
/-- info: 'Navier.Verification.ProgramPassage.composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.composed
/-- info: 'Navier.Verification.ProgramPassage.rejected_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.rejected_terminal
/-- info: 'Navier.Verification.ProgramPassage.completed_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.completed_handoff
/-- info: 'Navier.Verification.ProgramPassage.downstream_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.downstream_iff
/-- info: 'Navier.Verification.ProgramPassage.retained_sender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.retained_sender
/-- info: 'Navier.Verification.ProgramPassage.public_completed_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramPassage.public_completed_handoff
