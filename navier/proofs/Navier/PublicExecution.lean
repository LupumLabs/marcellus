import Navier.CheckedExecution
import Navier.PublicError
import Navier.PublicInterval

/-! The generated public caller restores its whole owner around the checked return. -/

namespace Navier.SourceProofs.PublicExecution

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory

variable [PublicTypes] [PublicOperations]

abbrev Preflight :=
  Simulation.advance_until_checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStateResultDelayIntervalHybridError

abbrev Build :=
  Simulation.advance_until_checked.closure_1.Insts.CoreOpsFunctionFnOncePairDelayIntervalSharedStateResultPairStateAcceptanceHybridError

abbrev RawReturn := core.result.Result (State × InventoryAcceptance) HybridError × Simulation × InventoryBudget

def inner (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) : Result (CheckedExecution.RawReturn HybridError) :=
  delay.execute_checked_delay Preflight Build initial.state initial.budget initial.model.cells policy checks target
    (initial.model, initial.initial_inventory, initial.tolerance)

def frame (initial : Simulation) (returned : CheckedExecution.RawReturn HybridError) : RawReturn :=
  (match returned.1 with
    | .Ok value => .Ok value
    | .Err error => .Err (PublicError.label error),
   { initial with state := returned.2.1, budget := returned.2.2.1 }, returned.2.2.2)

theorem source_eq (initial : Simulation) (target : F64) (policy : InventoryPolicy) (checks : InventoryBudget) :
    Simulation.advance_until_checked initial target policy checks = (do
      let returned ← inner initial target policy checks
      ok (frame initial returned)) := by
  unfold Simulation.advance_until_checked inner
  simp only [Preflight, Build, periodic.PeriodicTransport.impl.cells, bind_tc_ok]
  congr 1
  funext returned
  rcases returned with ⟨decision, state, budget, work⟩
  cases decision <;> simp [frame, PublicError.from_checked_spec]

theorem returned_iff (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) (returned : RawReturn) :
    Simulation.advance_until_checked initial target policy checks = ok returned ↔
      ∃ result, inner initial target policy checks = ok result ∧ frame initial result = returned := by
  rw [source_eq]
  cases call : inner initial target policy checks with
  | fail _ => simp!
  | div => simp!
  | ok result => rcases result with ⟨decision, state, budget, work⟩; simp!

/-- Unused controller and model fields survive both success and ordinary refusal. -/
theorem returned_frame (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) (returned : RawReturn)
    (actual : Simulation.advance_until_checked initial target policy checks = ok returned) :
    returned.2.1.gate = initial.gate ∧ returned.2.1.model = initial.model ∧
      returned.2.1.initial_inventory = initial.initial_inventory ∧
      returned.2.1.tolerance = initial.tolerance := by
  obtain ⟨result, _, same⟩ := (returned_iff initial target policy checks returned).mp actual
  subst returned
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem project_success (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) (value : State × InventoryAcceptance) (owner : Simulation)
    (work : InventoryBudget)
    (actual : Simulation.advance_until_checked initial target policy checks = ok (.Ok value, owner, work)) :
    inner initial target policy checks = ok (.Ok value, owner.state, owner.budget, work) := by
  obtain ⟨⟨decision, state, budget, returnedWork⟩, call, same⟩ :=
    (returned_iff initial target policy checks (.Ok value, owner, work)).mp actual
  cases decision with
  | Err error => simp [frame] at same
  | Ok returned =>
    simp only [frame, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
    rcases same with ⟨rfl, ownerEq, rfl⟩
    have stateEq := congrArg Simulation.state ownerEq
    have budgetEq := congrArg Simulation.budget ownerEq
    simpa only [← stateEq, ← budgetEq] using call

/-- The retained interval and numerical result come from the same successful call. -/
theorem success_trace (initial : Simulation) (target : F64) (policy : Policy.AdmittedPolicy)
    (checks : InventoryBudget) (value : State × InventoryAcceptance) (owner : Simulation)
    (work : InventoryBudget)
    (actual : Simulation.advance_until_checked initial target policy.val checks = ok (.Ok value, owner, work)) :
    ∃ retained, policy.val.cells = initial.model.cells ∧
      interval.DelayInterval.new initial.state.time target = ok (.Ok retained) ∧
      delay.DelayBuilder.build ⟨initial.model, initial.initial_inventory, initial.tolerance, retained⟩
        initial.state = ok (.Ok (owner.state, value.2.measured)) := by
  have called := project_success initial target policy.val checks value owner work actual
  obtain ⟨retained, shape, ready, built, _⟩ :=
    CheckedExecution.success_trace Preflight Build initial.state initial.budget initial.model.cells policy checks target
      (initial.model, initial.initial_inventory, initial.tolerance) value.1 value.2 owner.state owner.budget work called
  exact ⟨retained, shape, ready, built⟩

theorem project_refusal (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) (error : HybridError) (owner : Simulation) (work : InventoryBudget)
    (actual : Simulation.advance_until_checked initial target policy checks = ok (.Err error, owner, work)) :
    ∃ cause, PublicError.label cause = error ∧
      inner initial target policy checks = ok (.Err cause, owner.state, owner.budget, work) := by
  obtain ⟨⟨decision, state, budget, returnedWork⟩, call, same⟩ :=
    (returned_iff initial target policy checks (.Err error, owner, work)).mp actual
  cases decision with
  | Ok value => simp [frame] at same
  | Err cause =>
    simp only [frame, Prod.mk.injEq, core.result.Result.Err.injEq] at same
    rcases same with ⟨label, ownerEq, rfl⟩
    have stateEq := congrArg Simulation.state ownerEq
    have budgetEq := congrArg Simulation.budget ownerEq
    exact ⟨cause, label, by simpa only [← stateEq, ← budgetEq] using call⟩

omit [PublicOperations] in
theorem cells_spec (model : periodic.PeriodicTransport) :
    periodic.PeriodicTransport.impl.cells model = ok model.cells := rfl

theorem failure_iff (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget)
    (error : Aeneas.Std.Error) :
    Simulation.advance_until_checked initial target policy checks = .fail error ↔
      inner initial target policy checks = .fail error := by
  rw [source_eq]
  cases call : inner initial target policy checks <;> simp! [call]

theorem divergence_iff (initial : Simulation) (target : F64) (policy : InventoryPolicy)
    (checks : InventoryBudget) :
    Simulation.advance_until_checked initial target policy checks = .div ↔
      inner initial target policy checks = .div := by
  rw [source_eq]
  cases call : inner initial target policy checks <;> simp! [call]

end Navier.SourceProofs.PublicExecution

/-- info: 'Navier.SourceProofs.PublicExecution.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.source_eq

/-- info: 'Navier.SourceProofs.PublicExecution.returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.returned_iff

/-- info: 'Navier.SourceProofs.PublicExecution.returned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.returned_frame

/-- info: 'Navier.SourceProofs.PublicExecution.success_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.success_trace

/-- info: 'Navier.SourceProofs.PublicExecution.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.failure_iff

/-- info: 'Navier.SourceProofs.PublicExecution.divergence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.divergence_iff

/-- info: 'Navier.SourceProofs.PublicExecution.project_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.project_success

/-- info: 'Navier.SourceProofs.PublicExecution.project_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.project_refusal

/-- info: 'Navier.SourceProofs.PublicExecution.cells_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.PublicExecution.cells_spec
