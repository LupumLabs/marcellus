import Navier.Program.Execution

/-! Completion dispatch follows the actual upstream return and receiver call. -/

namespace Navier.SourceProofs.Program.Dispatch

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations] [ProgramOperations]
variable (cancel : core.ops.function.FnMut C Unit Bool)
  (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner))
  (program : hybrid.program.Program) (start : Owner) (policy : InventoryPolicy)
  (cancelled : C) (receive : D)

/-- The intermediate owner belongs to the sender; the final owner is the receiver's return. -/
theorem completed_iff (steps : alloc.vec.Vec Step) (value : R) (returned : Owner) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩ ↔
    ∃ middle : Owner,
      hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel) ∧
      receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = ok (value, returned) := by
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
      | Cancelled next => simp
      | FuelExhausted next => simp
      | Refused instruction error => simp
      | Completed trivial =>
        cases trivial
        simp only [bind_tc_ok]
        change ((do
          let (output, owner) ← receiver.call_once receive (⟨simulation, checks, fuel⟩, alloc.vec.Vec.deref published)
          ok (⟨.Ok ⟨published, .Completed output⟩, owner⟩ : hybrid.program.Dispatch R)) =
          ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) ↔ _
        constructor
        · intro completed
          cases called : receiver.call_once receive (⟨simulation, checks, fuel⟩, alloc.vec.Vec.deref published) with
          | fail error => simp [called] at completed
          | div => simp [called] at completed
          | ok result =>
            rcases result with ⟨output, owner⟩
            simp only [called, bind_tc_ok] at completed
            rcases completed with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨simulation, checks, fuel⟩, rfl, called⟩
        · rintro ⟨⟨s, c, f⟩, same, called⟩
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq,
            hybrid.program.Execution.mk.injEq, and_true] at same
          rcases same with ⟨rfl, rfl, rfl, rfl⟩
          rw [called]
          rfl

/-- Failure and divergence of the selected receiver remain outer outcomes. -/
theorem completed_call (steps : alloc.vec.Vec Step) (middle : Owner)
    (actual : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive = (do
      let (value, returned) ← receiver.call_once receive (middle, alloc.vec.Vec.deref steps)
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) := by
  rw [hybrid.program.Program.execute_then, actual]
  rfl

variable {cancel program start policy cancelled}

theorem cancelled_return (steps : alloc.vec.Vec Step) (next : Usize) (returned : Owner)
    (actual : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, .Cancelled next⟩, returned.simulation, returned.checks, returned.fuel)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Cancelled next⟩, returned⟩ := by
  rw [hybrid.program.Program.execute_then, actual]
  rfl

theorem exhausted_return (steps : alloc.vec.Vec Step) (next : Usize) (returned : Owner)
    (actual : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, .FuelExhausted next⟩, returned.simulation, returned.checks, returned.fuel)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .FuelExhausted next⟩, returned⟩ := by
  rw [hybrid.program.Program.execute_then, actual]
  rfl

theorem refused_return (steps : alloc.vec.Vec Step) (index : Usize) (error : HybridError) (returned : Owner)
    (actual : hybrid.program.Program.execute cancel program start.simulation policy start.checks start.fuel cancelled =
      ok (.Ok ⟨steps, .Refused index error⟩, returned.simulation, returned.checks, returned.fuel)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Ok ⟨steps, .Refused index error⟩, returned⟩ := by
  rw [hybrid.program.Program.execute_then, actual]
  rfl

theorem allocation_return (error : alloc.collections.TryReserveError)
    (refused : ProgramOperations.reserve (alloc.vec.Vec.new Step) (capacity program start.fuel) = ok (.Err error)) :
    hybrid.program.Program.execute_then cancel receiver program start policy cancelled receive =
      ok ⟨.Err error, start⟩ := by
  have actual := allocation_refused (cancel := cancel) (simulation := start.simulation)
    (work := start.checks) (cancelled := cancelled) (policy := policy) error refused
  rw [hybrid.program.Program.execute_then, actual]
  rfl

end Navier.SourceProofs.Program.Dispatch

/-- info: 'Navier.SourceProofs.Program.Dispatch.completed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.completed_iff

/-- info: 'Navier.SourceProofs.Program.Dispatch.completed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.completed_call

/-- info: 'Navier.SourceProofs.Program.Dispatch.cancelled_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.cancelled_return

/-- info: 'Navier.SourceProofs.Program.Dispatch.exhausted_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.exhausted_return

/-- info: 'Navier.SourceProofs.Program.Dispatch.refused_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.refused_return

/-- info: 'Navier.SourceProofs.Program.Dispatch.allocation_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.Dispatch.allocation_return
