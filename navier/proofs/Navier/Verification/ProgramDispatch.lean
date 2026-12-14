import Navier.Program.Dispatch
import Navier.Verification.ProgramHistory

/-! The dispatched owner's history comes from the same completed source call. -/

namespace Navier.Verification.ProgramDispatch

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Program
open hybrid.program

variable [PublicTypes] [PublicOperations] [ProgramOperations]

/-- Sender accounting ends at `middle`; receiver effects belong to its own call equation. -/
theorem completed_history
    (cancel : core.ops.function.FnMut C Unit Bool)
    (receiver : core.ops.function.FnOnce D (Owner × Slice Step) (R × Owner))
    (program : hybrid.program.Program) (start : Owner) (policy : Policy.AdmittedPolicy)
    (cancelled : C) (receive : D) (steps : alloc.vec.Vec Step) (value : R) (returned : Owner)
    (actual : hybrid.program.Program.execute_then cancel receiver program start policy.val cancelled receive =
      ok ⟨.Ok ⟨steps, .Completed value⟩, returned⟩) :
    ∃ middle : Owner,
      hybrid.program.Program.execute cancel program start.simulation policy.val start.checks start.fuel cancelled =
        ok (.Ok ⟨steps, .Completed ()⟩, middle.simulation, middle.checks, middle.fuel) ∧
      receiver.call_once receive (middle, alloc.vec.Vec.deref steps) = ok (value, returned) ∧
      middle.fuel.remaining.val + steps.val.length = start.fuel.remaining.val ∧
      ∃ checked : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build
          start.simulation.model.cells policy (PublicReturn.project (start.simulation, start.checks))
            (PublicReturn.project (middle.simulation, middle.checks)),
        steps.val.map Step.receipt = checked.values.map Prod.snd ∧
        ProgramHistory.stoppedError checked = none ∧
        Nonempty (ProgramHistory.Aligned program.instructions start.simulation.model.cells policy
          (initial program start.simulation start.checks start.fuel cancelled)
          (middle.simulation, middle.checks, middle.fuel.remaining, steps, .Completed ()) checked) := by
  obtain ⟨middle, executed, called⟩ :=
    (Program.Dispatch.completed_iff cancel receiver program start policy.val cancelled receive steps value returned).mp actual
  have accounting := execute_accounting _ _ _ _ executed
  obtain ⟨checked, published, noRefusal, aligned⟩ := ProgramHistory.execute_history program
    start.simulation start.checks start.fuel cancelled _ _ _ _ executed
  refine ⟨middle, executed, called, ?_, checked, published, noRefusal, aligned⟩
  simpa only [refusalCost, Nat.add_zero] using accounting.1

end Navier.Verification.ProgramDispatch

/-- info: 'Navier.Verification.ProgramDispatch.completed_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramDispatch.completed_history
