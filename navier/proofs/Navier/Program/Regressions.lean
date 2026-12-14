import Navier.Program.Progress

/-! Stop priority and untouched prefixes at synchronous control boundaries. -/

namespace Navier.SourceProofs.Program

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open hybrid.program

variable [PublicTypes] [PublicOperations]
variable (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Instruction)
  (policy : InventoryPolicy) (simulation : Simulation) (work : InventoryBudget)
  (remaining : Usize) (cancelled : C) (steps : alloc.vec.Vec Step)

theorem terminal_before_callback :
    body cancel source policy (cursor .Stop simulation work remaining cancelled steps) =
      ok (.done (simulation, work, remaining, steps, .Completed ())) := by
  rw [body_source]
  cases simulation
  rfl

theorem cancellation_before_empty_fuel (index : Usize) (cancelled' : C)
    (stopped : cancel.call_mut cancelled () = ok (true, cancelled')) :
    body cancel source policy (cursor (.Instruction index) simulation work 0#usize cancelled steps) =
      ok (.done (simulation, work, 0#usize, steps, .Cancelled index)) := by
  rw [body_source]
  cases simulation
  simp! [step, cursor, owner, stopped]

theorem fuel_before_source_index (index : Usize) (cancelled' : C)
    (continued : cancel.call_mut cancelled () = ok (false, cancelled')) :
    body cancel source policy (cursor (.Instruction index) simulation work 0#usize cancelled steps) =
      ok (.done (simulation, work, 0#usize, steps, .FuelExhausted index)) := by
  rw [body_source]
  cases simulation
  simp! [step, cursor, owner, continued]

theorem callback_failure (index : Usize) (error : Aeneas.Std.Error)
    (failed : cancel.call_mut cancelled () = .fail error) :
    body cancel source policy (cursor (.Instruction index) simulation work remaining cancelled steps) = .fail error := by
  rw [body_source]
  cases simulation
  simp! [step, cursor, owner, failed]

theorem callback_divergence (index : Usize)
    (diverged : cancel.call_mut cancelled () = .div) :
    body cancel source policy (cursor (.Instruction index) simulation work remaining cancelled steps) = .div := by
  rw [body_source]
  cases simulation
  simp! [step, cursor, owner, diverged]

theorem last_slot_refusal {before : Cursor C} {returned : Returned}
    (history : Run cancel source policy before returned) (valid : ValidSource source.val)
    (index refusedIndex : Usize) (error : HybridError)
    (selected : before.1 = .Instruction index) (last : index.val + 1 = source.val.length)
    (refused : returned.2.2.2.2 = .Refused refusedIndex error) : history.length = 0 := by
  have bound := history.calls_bound valid
  simp only [selected, refused, refusalCost] at bound
  rw [← last, Nat.add_sub_cancel_left] at bound
  omega

omit [PublicTypes] [PublicOperations] in
theorem observation_back_edge_invalid (length : Nat) (index : Usize) (observation : observation.DelayObservation) :
    ¬ValidNext length index.val (.Observe observation .Stop (.Instruction index)) := by
  simp [ValidNext, ValidTarget]

omit [PublicTypes] [PublicOperations] in
theorem observation_outside_edge_invalid (index length : Usize) (observation : observation.DelayObservation) :
    ¬ValidNext length.val index.val (.Observe observation (.Instruction length) .Stop) := by
  simp [ValidNext, ValidTarget]

end Navier.SourceProofs.Program

/-- info: 'Navier.SourceProofs.Program.terminal_before_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.terminal_before_callback
/-- info: 'Navier.SourceProofs.Program.cancellation_before_empty_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.cancellation_before_empty_fuel
/-- info: 'Navier.SourceProofs.Program.fuel_before_source_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.fuel_before_source_index
/-- info: 'Navier.SourceProofs.Program.callback_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.callback_failure
/-- info: 'Navier.SourceProofs.Program.callback_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.callback_divergence

/-- info: 'Navier.SourceProofs.Program.last_slot_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.last_slot_refusal

/-- info: 'Navier.SourceProofs.Program.observation_back_edge_invalid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.observation_back_edge_invalid

/-- info: 'Navier.SourceProofs.Program.observation_outside_edge_invalid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Program.observation_outside_edge_invalid
