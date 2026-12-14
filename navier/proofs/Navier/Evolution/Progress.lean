import Navier.Evolution.Gate
import Navier.Release.Progress
import Navier.Endpoint.Progress
import MinervaOrder.SpineProgress

/-! The generated driver progresses when its reached effect capabilities return. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result NavierSource
open NavierEvolutionSource.hybrid.evolution

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

/-- Only the requested public numerical caller must return; ordinary refusal is allowed. -/
def CallerReturns (source : Owner) : Request → Prop
  | .Delay horizon limit => ∃ result,
      NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
        source.simulation horizon limit source.rhs source.endpoint = ok result
  | .Release => ∃ result,
      NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release = ok result

theorem release_returns (source : Owner)
    (aligned : Navier.ReleasePreparation.Aligned source.simulation.gate)
    (native : PublicRelease.NativeReturns source.simulation) : CallerReturns source .Release :=
  PublicRelease.release_total source.simulation source.release aligned native

theorem delay_returns (source : Owner) (horizon : F64)
    (limit : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (admitted : Admitted (.Delay horizon limit))
    (native : PublicEndpoint.NativeReturns source.simulation horizon) : CallerReturns source (.Delay horizon limit) := by
  obtain ⟨word, actual⟩ := admitted
  have valid := Arithmetic.EndpointLimits.from_bits_spec word
  simp only [actual, WP.spec_ok] at valid
  exact PublicEndpoint.advance_total source.simulation horizon limit valid.2 native source.rhs source.endpoint

/-- Ordinary returns at the reached native leaves; validity is propagated separately. -/
def NativeReturns (source : Owner) : Request → Prop
  | .Delay horizon _ => PublicEndpoint.NativeReturns source.simulation horizon
  | .Release => PublicRelease.NativeReturns source.simulation

theorem caller_returns (source : Owner) (request : Request) (admitted : Admitted request)
    (aligned : Navier.ReleasePreparation.Aligned source.simulation.gate) (native : NativeReturns source request) :
    CallerReturns source request := by
  cases request with
  | Delay horizon limit => exact delay_returns source horizon limit admitted native
  | Release => exact release_returns source aligned native

theorem apply_returns (source : Owner) (request : Request) (available : CallerReturns source request) :
    ∃ decision target, Owner.apply source request = ok (decision, target) := by
  cases request with
  | Delay horizon limit =>
    obtain ⟨⟨result, simulation, rhs, endpoint⟩, called⟩ := available
    cases result <;>
      simp! only [Owner.apply, NavierEvolutionSource.hybrid.horizon.Horizon.value,
        NavierEvolutionSource.hybrid.Simulation.advance_until_audited, called, bind_tc_ok] <;>
      exact ⟨_, _, rfl⟩
  | Release =>
    obtain ⟨⟨result, simulation, release⟩, called⟩ := available
    cases result <;>
      simp! only [Owner.apply, NavierEvolutionSource.hybrid.audit.Simulation.release_audited, called, bind_tc_ok] <;>
      exact ⟨_, _, rfl⟩

structure CursorValid (source : alloc.vec.Vec Request) (fuel : Nat) (before : Cursor C) : Prop where
  index : before.2.2.val.length ≤ source.val.length
  credit : before.1.fuel.remaining.val + before.2.2.val.length = fuel

omit [PublicOperations] [NavierReleaseCallerSource.Operations] in
theorem initial_valid (source : alloc.vec.Vec Request) (owner : Owner) (cancelled : C) :
    CursorValid source owner.fuel.remaining.val (initial owner cancelled) := by
  exact ⟨by simp [initial, alloc.vec.Vec.new], by simp [initial, alloc.vec.Vec.new]⟩

theorem Committed.valid {source : alloc.vec.Vec Request} {before after : Cursor C} {fuel : Nat}
    (step : Committed source before after) (valid : CursorValid source fuel before) : CursorValid source fuel after := by
  have inside := (indexed_member _ _ _ step.indexed).1
  have debit := step.fuel
  have published := congrArg List.length step.published
  simp only [List.length_append, List.length_singleton] at published
  change before.2.2.val.length < source.val.length at inside
  obtain ⟨_, credit⟩ := valid
  exact ⟨by omega, by omega⟩

/-- Completed, cancelled and exhausted cursors do not require a numerical call. -/
structure EffectsReturn (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) : Prop where
  poll : alloc.vec.Vec.len before.2.2 ≠ alloc.vec.Vec.len source → ∃ stop next, cancel.call_mut before.2.1 () = ok (stop, next)
  call : ∀ next, cancel.call_mut before.2.1 () = ok (false, next) →
    ∀ credit, NavierEvolutionSource.hybrid.program.Fuel.charge before.1.fuel = ok (true, credit) →
    ∀ request, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source (alloc.vec.Vec.len before.2.2) = ok request →
      CallerReturns { before.1 with fuel := credit } request

/-- Cancellation and native numerical effects are required only after their preflights. -/
structure NativeEffectsReturn (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) : Prop where
  poll : alloc.vec.Vec.len before.2.2 ≠ alloc.vec.Vec.len source → ∃ stop next, cancel.call_mut before.2.1 () = ok (stop, next)
  call : ∀ next, cancel.call_mut before.2.1 () = ok (false, next) →
    ∀ credit, NavierEvolutionSource.hybrid.program.Fuel.charge before.1.fuel = ok (true, credit) →
    ∀ request, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source (alloc.vec.Vec.len before.2.2) = ok request →
      NativeReturns { before.1 with fuel := credit } request

theorem EffectsReturn.of_native (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) (valid : ∀ request ∈ source.val, Admitted request)
    (aligned : Navier.ReleasePreparation.Aligned before.1.simulation.gate)
    (effects : NativeEffectsReturn cancel source before) : EffectsReturn cancel source before :=
  ⟨effects.poll, fun next polled credit charged request indexed =>
    caller_returns { before.1 with fuel := credit } request (valid request (indexed_member _ _ _ indexed).2) aligned
      (effects.call next polled credit charged request indexed)⟩

theorem reached_effects (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) (valid : ∀ request ∈ source.val, Admitted request)
    (aligned : Navier.ReleasePreparation.Aligned before.1.simulation.gate)
    (effects : (system cancel source).interior (NativeEffectsReturn cancel source) before) :
    (system cancel source).interior (EffectsReturn cancel source) before := by
  intro after reached
  obtain ⟨word, path⟩ := (MinervaOrder.Spine.LTS.reach_iff_path _).mp reached
  exact EffectsReturn.of_native cancel source after valid (path_aligned path aligned) (effects reached)

theorem body_progress (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) (fuel : Nat) (bounded : source.val.length ≤ 256)
    (valid : CursorValid source fuel before) (effects : EffectsReturn cancel source before) :
    ∃ transition, body cancel source before = ok transition := by
  rcases before with ⟨owner, cancelled, receipts⟩
  by_cases completed : alloc.vec.Vec.len receipts = alloc.vec.Vec.len source
  · exact ⟨.done (owner, receipts, .Completed), by simp! only [body, Sequence.execute_loop.body, completed, ↓reduceIte]⟩
  obtain ⟨stop, cancelled', polled⟩ := effects.poll completed
  cases stop with
  | true =>
    exact ⟨.done (owner, receipts, .Cancelled), by simp! only [body, Sequence.execute_loop.body, completed, ↓reduceIte, polled, bind_tc_ok]⟩
  | false =>
    obtain ⟨available, credit, charged, amount⟩ := charge_spec owner.fuel
    cases available with
    | false =>
      exact ⟨.done ({ owner with fuel := credit }, receipts, .FuelExhausted), by simp! only [body, Sequence.execute_loop.body, completed, ↓reduceIte,
        polled, charged, bind_tc_ok, Bool.false_eq_true]⟩
    | true =>
      have inside : (alloc.vec.Vec.len receipts).val < source.val.length := by
        have bound := valid.index
        simp only at bound
        scalar_tac
      obtain ⟨request, indexed, _⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec source (alloc.vec.Vec.len receipts) inside)
      rw [← alloc.vec.Vec.index_slice_index] at indexed
      obtain ⟨decision, target, called⟩ := apply_returns _ _ (effects.call cancelled' polled credit charged request indexed)
      cases decision with
      | Err error =>
        exact ⟨.done (target, receipts, .Refused error), by simp! only [body, Sequence.execute_loop.body, completed, ↓reduceIte,
          polled, charged, indexed, called, bind_tc_ok, Bool.false_eq_true]⟩
      | Ok receipt =>
        have small : receipts.val.length < 256 := by
          exact inside.trans_le bounded
        have room : receipts.val.length < Usize.max := lt_of_lt_of_le small (by scalar_tac)
        obtain ⟨appended, pushed, _⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec receipts receipt room)
        exact ⟨.cont (target, cancelled', appended), by simp! only [body, Sequence.execute_loop.body, completed, ↓reduceIte,
          polled, charged, indexed, called, pushed, bind_tc_ok, Bool.false_eq_true]⟩

/-- Fuel rules out infinite committed paths; a stuck effect is not an ordinary return. -/
theorem must_complete (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) : (system cancel source).MustComplete before := by
  generalize amount : before.1.fuel.remaining.val = n
  induction n using Nat.strong_induction_on generalizing before with
  | h n ih =>
    refine Acc.intro before ?_
    rintro after ⟨_, actual, _⟩
    obtain ⟨step⟩ := body_returned cancel source before _ actual
    have debit := step.fuel
    exact ih after.1.fuel.remaining.val (by omega) after rfl

theorem path_valid {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before after : Cursor C} {word : List Receipt} {fuel : Nat}
    (path : (system cancel source).Path word before after) (valid : CursorValid source fuel before) :
    CursorValid source fuel after := by
  induction path with
  | nil => exact valid
  | cons step rest ih =>
    obtain ⟨committed⟩ := body_returned cancel source _ _ step.1
    exact ih (committed.valid valid)

theorem run_of_path {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before last : Cursor C} {word : List Receipt} {returned : Returned}
    (path : (system cancel source).Path word before last)
    (stopped : body cancel source last = ok (.done returned)) : Nonempty (Run cancel source before returned) := by
  induction path with
  | nil => exact ⟨.stopped stopped⟩
  | cons step rest ih =>
    obtain ⟨tail⟩ := ih stopped
    exact ⟨.continued step.1 tail⟩

theorem run_progress (cancel : core.ops.function.FnMut C Unit Bool) (source : alloc.vec.Vec Request)
    (before : Cursor C) (fuel : Nat) (bounded : source.val.length ≤ 256)
    (valid : CursorValid source fuel before)
    (effects : (system cancel source).interior (EffectsReturn cancel source) before) :
    ∃ returned, run cancel source before = ok returned := by
  obtain ⟨last, reached, terminal⟩ := (must_complete cancel source before).hasCompletion
  obtain ⟨word, path⟩ := (MinervaOrder.Spine.LTS.reach_iff_path _).mp reached
  obtain ⟨transition, actual⟩ := body_progress cancel source last fuel bounded (path_valid path valid) (effects reached)
  cases transition with
  | cont after =>
    obtain ⟨step⟩ := body_returned cancel source last _ actual
    exact False.elim (terminal step.receipt after ⟨actual, step.published⟩)
  | done returned =>
    obtain ⟨history⟩ := run_of_path path actual
    exact ⟨returned, history.erases⟩

/-- Reservation may refuse; reached callbacks and numerical calls may also return ordinary errors. -/
theorem execute_progress [operations : ProgramOperations]
    (cancel : core.ops.function.FnMut C Unit Bool) (sequence : Sequence) (source : Owner) (cancelled : C)
    (bounded : sequence.requests.val.length ≤ 256)
    (reservation : ∃ decision, operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok decision)
    (effects : operations.reserve (alloc.vec.Vec.new Receipt) (capacity sequence source) = ok (.Ok ()) →
      (system cancel sequence.requests).interior (EffectsReturn cancel sequence.requests) (initial source cancelled)) :
    ∃ returned, Sequence.execute cancel sequence source cancelled = ok returned := by
  obtain ⟨decision, reserved⟩ := reservation
  cases decision with
  | Err error => exact ⟨⟨.Err error, source⟩, allocation_refused error reserved⟩
  | Ok trivial =>
    cases trivial
    obtain ⟨returned, executed⟩ := run_progress cancel sequence.requests (initial source cancelled)
      source.fuel.remaining.val bounded (initial_valid _ _ _) (effects reserved)
    exact ⟨finish returned, by rw [execute_source, reserved]; simp only [bind_tc_ok, executed]⟩

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.release_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.release_returns

/-- info: 'Navier.SourceProofs.Evolution.delay_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.delay_returns

/-- info: 'Navier.SourceProofs.Evolution.caller_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.caller_returns

/-- info: 'Navier.SourceProofs.Evolution.EffectsReturn.of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.EffectsReturn.of_native

/-- info: 'Navier.SourceProofs.Evolution.reached_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.reached_effects

/-- info: 'Navier.SourceProofs.Evolution.apply_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.apply_returns

/-- info: 'Navier.SourceProofs.Evolution.initial_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.initial_valid

/-- info: 'Navier.SourceProofs.Evolution.Committed.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Committed.valid

/-- info: 'Navier.SourceProofs.Evolution.body_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.body_progress

/-- info: 'Navier.SourceProofs.Evolution.must_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.must_complete

/-- info: 'Navier.SourceProofs.Evolution.path_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.path_valid

/-- info: 'Navier.SourceProofs.Evolution.run_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.run_of_path

/-- info: 'Navier.SourceProofs.Evolution.run_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.run_progress

/-- info: 'Navier.SourceProofs.Evolution.execute_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.execute_progress
