import Navier.GuardedRunBeginSource.Funs
import Navier.Verification.EpisodeRefusal
import Navier.Verification.GuardedRunExecution.Public

/-! Normal returns of the actual public begin retain the private producer,
factory provenance and the one public call debit. Native numerical operations
remain explicit parameters; no totality of begin is asserted. -/
namespace Navier.Verification.GuardedRunBegin

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open reference.transport.periodic.audit.affine.time.guard
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.GuardedRunAccounting

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

/-- Round trip for the exact ordinary callback emitted at `stage_delay`. -/
theorem branch_inline_inverse {T E : Type}
    (cf : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible E) T) :
    core.result.Result.Insts.CoreOpsTry.branch
      ((fun cf1 =>
        match (cf1 : core.ops.control_flow.ControlFlow (core.result.Result
          core.convert.Infallible E) T) with
        | core.ops.control_flow.ControlFlow.Continue v => core.result.Result.Ok v
        | core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) =>
          core.result.Result.Err e) cf) = ok cf := by
  cases cf with
  | Continue value => rfl
  | Break residual =>
    cases residual with
    | Ok impossible => cases impossible
    | Err error => rfl

/-- The same emitted callback restores the input of the existing branch operation. -/
theorem inline_inverse_branch {T E : Type} (returned : core.result.Result T E) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch returned
      ok ((fun cf1 =>
        match (cf1 : core.ops.control_flow.ControlFlow (core.result.Result
          core.convert.Infallible E) T) with
        | core.ops.control_flow.ControlFlow.Continue v => core.result.Result.Ok v
        | core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) =>
          core.result.Result.Err e) cf)) = ok returned := by
  cases returned <;> rfl

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

abbrev BeginReturned := core.result.Result GuardedRun GuardedBeginRefusal
abbrev PendingReturned := core.result.Result PendingGuardedDelay EpisodeError

omit [NavierSource.PublicOperations] in
/-- These are the concrete imported Minerva projections, including the actual marking. -/
theorem remaining_actions_projection (simulation : hybrid.Simulation) :
    hybrid.Simulation.remaining_actions simulation = ok simulation.gate.state.remaining := rfl

omit [NavierSource.PublicOperations] in
theorem marking_projection (simulation : hybrid.Simulation) :
    hybrid.Simulation.marking simulation =
      ok (alloc.vec.Vec.deref simulation.gate.state.marking) := rfl

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem manifest_clone (manifest : Manifest) :
    Manifest.Insts.CoreCloneClone.clone manifest = ok manifest := by
  obtain ⟨entries, called, same⟩ := WP.spec_imp_exists
    (Array.clone_spec (s := manifest.entries)
      (clone := CellDelayBoundary.Insts.CoreCloneClone.clone) (by intro value _; rfl))
  subst entries
  simp! only [Manifest.Insts.CoreCloneClone.clone, core.array.CloneArray.clone,
    called, bind_tc_ok,
    core.clone.impls.CloneUsize.clone, lift]

/-- The exact private owner assembled by the public ReferenceEpisode projection. -/
def projectedOwner (owner : ReferenceEpisode) (next actions marking : Std.U64) : EpisodeDelayOwner :=
  { physical := {
      state := owner.simulation.state,
      budget := owner.simulation.budget,
      model := owner.simulation.model,
      initial_inventory := owner.simulation.initial_inventory,
      tolerance := owner.simulation.tolerance },
    origin := owner.origin,
    motion := owner.motion,
    radius := owner.radius,
    elapsed := owner.elapsed,
    ordinal := ⟨owner.ordinal, next⟩,
    packet := owner.packet,
    actions, marking }

/-- Only the six borrowed fields are transported back through the public owner. -/
def restoreReference (owner : ReferenceEpisode) (supplied : EpisodeDelayOwner) : ReferenceEpisode :=
  { owner with
    simulation := { owner.simulation with
      state := supplied.physical.state,
      budget := supplied.physical.budget },
    radius := supplied.radius,
    elapsed := supplied.elapsed,
    ordinal := supplied.ordinal.current,
    packet := supplied.packet }

def retainAttempts (owner : GuardedEpisode) (attempts : Std.U64) : GuardedEpisode :=
  { owner with episode := { owner.episode with simulation := { owner.episode.simulation with
      budget := { owner.episode.simulation.budget with attempts } } } }

/-- A normal projected call witnesses its actual accessors and index-zero read. -/
structure Projection (owner : ReferenceEpisode) where
  next : Std.U64
  actions : Std.U64
  markings : Slice Std.U64
  marking : Std.U64
  ordinal_call : U64.checked_add owner.ordinal 1#u64 = some next
  actions_call : hybrid.Simulation.remaining_actions owner.simulation = ok actions
  markings_call : hybrid.Simulation.marking owner.simulation = ok markings
  marking_call : Slice.index_usize markings 0#usize = ok marking

def Projection.owner {owner : ReferenceEpisode} (projection : Projection owner) : EpisodeDelayOwner :=
  projectedOwner owner projection.next projection.actions projection.marking

/-- Actual private staging and the six-field public restoration are kept together. -/
structure StageCall (owner : ReferenceEpisode) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : StageReturned) (back : StageReturned → ReferenceEpisode) where
  projection : Projection owner
  stageBack : StageReturned → EpisodeDelayOwner
  called : EpisodeDelayOwner.stage projection.owner target limit rhs endpoint =
    ok (returned, stageBack, afterRhs, afterEndpoint)
  backward : ∀ argument, back argument = restoreReference owner (stageBack argument)

/-- Ordinal overflow precedes all private staging and both external work budgets. -/
theorem stage_delay_ordinal (owner : ReferenceEpisode) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (overflow : U64.checked_add owner.ordinal 1#u64 = none) :
    ReferenceEpisode.stage_delay owner target limit rhs endpoint =
      ok (.Err .Ordinal, fun _ => owner, rhs, endpoint) := by
  simp! only [ReferenceEpisode.stage_delay, StageOrdinal.new, overflow, lift, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

/-- The ordinal refusal is separate from every actual private stage call. -/
theorem stage_delay_returned (owner : ReferenceEpisode) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (returned : StageReturned) (back : StageReturned → ReferenceEpisode)
    (actual : ReferenceEpisode.stage_delay owner target limit rhs endpoint =
      ok (returned, back, afterRhs, afterEndpoint)) :
    (U64.checked_add owner.ordinal 1#u64 = none ∧ returned = .Err .Ordinal ∧
      afterRhs = rhs ∧ afterEndpoint = endpoint ∧ ∀ argument, back argument = owner) ∨
    Nonempty (StageCall owner target limit rhs afterRhs endpoint afterEndpoint returned back) := by
  cases arithmetic : U64.checked_add owner.ordinal 1#u64 with
  | none =>
    rw [stage_delay_ordinal owner target limit rhs endpoint arithmetic] at actual
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | some next =>
    simp! only [ReferenceEpisode.stage_delay, StageOrdinal.new, arithmetic, lift, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch] at actual
    obtain ⟨actions, actions_call, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨markings, markings_call, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨marking, marking_call, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨fields, stage_call, actual⟩ := bind_returned _ _ _ actual
    rcases fields with ⟨result, stageBack, nextRhs, nextEndpoint⟩
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr ⟨⟨⟨next, actions, markings, marking, arithmetic,
      actions_call, markings_call, marking_call⟩, stageBack, stage_call, fun _ => rfl⟩⟩

/-- Exhaustion selects the return before invoking any owner operation. -/
theorem begin_zero_fuel (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (empty : fuel.remaining = 0#usize) :
    GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err ⟨fuel, .FuelExhausted⟩, fun _ => owner, rhs, endpoint) := by
  simp! only [GuardedRun.begin,
    Navier.Verification.GuardedRun.charge_exhausted fuel empty, bind_tc_ok,
    Bool.false_eq_true, ↓reduceIte]

theorem guarded_begin_ordinal (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
      ok (.Err .Ordinal, fun _ => owner, rhs, endpoint) := by
  simp! only [GuardedEpisode.begin_until_guarded,
    stage_delay_ordinal owner.episode target limit rhs endpoint overflow, bind_tc_ok]

/-- Ordinal refusal spends public call fuel but reaches no private stage. -/
theorem begin_ordinal_refusal (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (nonempty : fuel.remaining ≠ 0#usize)
    (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none) :
    ∃ issued, Fuel.charge fuel = ok (true, issued) ∧
      issued.remaining.val + 1 = fuel.remaining.val ∧
      GuardedRun.begin owner target limit fuel rhs endpoint =
        ok (.Err ⟨issued, .Episode .Ordinal⟩, fun _ => owner, rhs, endpoint) := by
  obtain ⟨issued, charged, paid⟩ := Navier.Verification.GuardedRun.charge_positive fuel nonempty
  refine ⟨issued, charged, paid, ?_⟩
  simp! only [GuardedRun.begin, charged, bind_tc_ok, ↓reduceIte,
    guarded_begin_ordinal owner target limit rhs endpoint overflow]

/-- The successful public wrapper retains the actual pending factory and callback. -/
theorem begin_success_wrapper (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (run : GuardedRun)
    (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Ok run, back, afterRhs, afterEndpoint)) :
    ∃ issued pending guardedBack factoryBack,
      Fuel.charge fuel = ok (true, issued) ∧ issued.remaining.val + 1 = fuel.remaining.val ∧
      GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
        ok (.Ok pending, guardedBack, afterRhs, afterEndpoint) ∧
      GuardedRun.from_pending pending issued = ok (run, factoryBack) ∧
      back (.Ok run) = guardedBack (.Ok pending) := by
  by_cases empty : fuel.remaining = 0#usize
  · rw [begin_zero_fuel owner target limit fuel rhs endpoint empty] at actual
    cases actual
  obtain ⟨issued, charged, paid⟩ := Navier.Verification.GuardedRun.charge_positive fuel empty
  simp! only [GuardedRun.begin, charged, bind_tc_ok, ↓reduceIte] at actual
  obtain ⟨fields, guarded_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, guardedBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err error => cases actual
  | Ok pending =>
    obtain ⟨fields, factory_call, actual⟩ := bind_returned _ _ _ actual
    rcases fields with ⟨produced, factoryBack⟩
    simp! only [GuardedRun.from_pending, Result.ok.injEq, Prod.mk.injEq] at factory_call
    rcases factory_call with ⟨rfl, rfl⟩
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨issued, pending, guardedBack, _, charged, paid, guarded_call, rfl, ?_⟩
    cases pending with
    | mk staged manifest request phase =>
      cases staged with
      | mk prepared radius elapsed ordinal packet next source snapshot =>
        cases prepared with
        | mk prepared assessment => cases prepared; rfl

/-- The guarded wrapper's successful constructor copies the manifest and request. -/
theorem guarded_success_wrapper (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PendingGuardedDelay) (back : PendingReturned → GuardedEpisode)
    (actual : GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
      ok (.Ok pending, back, afterRhs, afterEndpoint)) :
    ∃ staged stageBack factoryBack,
      ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint =
        ok (.Ok staged, stageBack, afterRhs, afterEndpoint) ∧
      PendingGuardedDelay.from_staged staged owner.manifest ⟨target, limit⟩ =
        ok (pending, factoryBack) ∧
      back (.Ok pending) = { owner with episode := stageBack (.Ok staged) } := by
  unfold GuardedEpisode.begin_until_guarded at actual
  obtain ⟨fields, stage_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, stageBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err error => cases actual
  | Ok staged =>
    simp! only [manifest_clone, bind_tc_ok] at actual
    obtain ⟨fields, factory_call, actual⟩ := bind_returned _ _ _ actual
    rcases fields with ⟨produced, factoryBack⟩
    simp! only [PendingGuardedDelay.from_staged, Result.ok.injEq, Prod.mk.injEq] at factory_call
    rcases factory_call with ⟨rfl, rfl⟩
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨staged, stageBack, _, stage_call, rfl, ?_⟩
    cases staged with
    | mk prepared radius elapsed ordinal packet next source snapshot =>
      cases prepared with
      | mk prepared assessment => cases prepared; rfl

/-- Every normal public refusal is either uncharged exhaustion or a charged owner refusal. -/
theorem begin_refused_wrapper (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (refusal : GuardedBeginRefusal)
    (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    (fuel.remaining = 0#usize ∧ refusal = ⟨fuel, .FuelExhausted⟩ ∧
      afterRhs = rhs ∧ afterEndpoint = endpoint ∧ ∀ argument, back argument = owner) ∨
    (∃ issued error guardedBack,
      Fuel.charge fuel = ok (true, issued) ∧ issued.remaining.val + 1 = fuel.remaining.val ∧
      refusal = ⟨issued, .Episode error⟩ ∧
      GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
        ok (.Err error, guardedBack, afterRhs, afterEndpoint) ∧
      ∀ argument, back argument = guardedBack (.Err error)) := by
  by_cases empty : fuel.remaining = 0#usize
  · rw [begin_zero_fuel owner target limit fuel rhs endpoint empty] at actual
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨empty, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨issued, charged, paid⟩ := Navier.Verification.GuardedRun.charge_positive fuel empty
  simp! only [GuardedRun.begin, charged, bind_tc_ok, ↓reduceIte] at actual
  obtain ⟨fields, guarded_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, guardedBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr ⟨issued, error, guardedBack, charged, paid, rfl, guarded_call, fun _ => rfl⟩
  | Ok pending =>
    simp! only [GuardedRun.from_pending, bind_tc_ok] at actual
    cases actual

/-- A normal guarded refusal carries the actual public stage return and a constant callback. -/
theorem guarded_refused_wrapper (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (error : EpisodeError) (back : PendingReturned → GuardedEpisode)
    (actual : GuardedEpisode.begin_until_guarded owner target limit rhs endpoint =
      ok (.Err error, back, afterRhs, afterEndpoint)) :
    ∃ stageBack,
      ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint =
        ok (.Err error, stageBack, afterRhs, afterEndpoint) ∧
      ∀ argument, back argument = { owner with episode := stageBack (.Err error) } := by
  unfold GuardedEpisode.begin_until_guarded at actual
  obtain ⟨fields, stage_call, actual⟩ := bind_returned _ _ _ actual
  rcases fields with ⟨returned, stageBack, nextRhs, nextEndpoint⟩
  cases returned with
  | Err refused =>
    simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨stageBack, stage_call, fun _ => rfl⟩
  | Ok staged =>
    simp! only [manifest_clone, PendingGuardedDelay.from_staged, bind_tc_ok] at actual
    cases actual

/-- A certificate issued only by an actual successful public begin. Its fuel grant
is the post-begin remainder used by the existing charged-history convention. -/
structure Success (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (run : GuardedRun)
    (back : BeginReturned → GuardedEpisode) where
  actual : GuardedRun.begin owner target limit fuel rhs endpoint =
    ok (.Ok run, back, afterRhs, afterEndpoint)
  issued : Fuel
  charged : Fuel.charge fuel = ok (true, issued)
  fuel_paid : issued.remaining.val + 1 = fuel.remaining.val
  staged : StagedEpisodeDelay
  referenceBack : StageReturned → ReferenceEpisode
  reference_call : ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint =
    ok (.Ok staged, referenceBack, afterRhs, afterEndpoint)
  projection : Projection owner.episode
  stageBack : StageReturned → EpisodeDelayOwner
  produced : EpisodeDelayOwner.stage projection.owner target limit rhs endpoint =
    ok (.Ok staged, stageBack, afterRhs, afterEndpoint)
  pendingBack : PendingGuardedDelay → StagedEpisodeDelay
  pending_factory : PendingGuardedDelay.from_staged staged owner.manifest ⟨target, limit⟩ =
    ok (run.pending, pendingBack)
  runBack : GuardedRun → PendingGuardedDelay
  run_factory : GuardedRun.from_pending run.pending issued = ok (run, runBack)
  work : Std.U64
  attempt_paid : work.val + 1 = owner.episode.simulation.budget.attempts.val
  custody : back (.Ok run) = retainAttempts owner work

/-- Actual success derives source staging, copied context, both factories and owner custody. -/
theorem begin_success (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (run : GuardedRun)
    (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Ok run, back, afterRhs, afterEndpoint)) :
    Nonempty (Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back) := by
  obtain ⟨issued, pending, guardedBack, runBack, charged, fuelPaid,
    guardedCall, runFactory, publicRestored⟩ :=
    begin_success_wrapper owner target limit fuel rhs afterRhs endpoint afterEndpoint run back actual
  obtain ⟨staged, referenceBack, pendingBack, referenceCall, pendingFactory, guardedRestored⟩ :=
    guarded_success_wrapper owner target limit rhs afterRhs endpoint afterEndpoint pending
      guardedBack guardedCall
  rcases stage_delay_returned owner.episode target limit rhs afterRhs endpoint afterEndpoint
      (.Ok staged) referenceBack referenceCall with early | stagedCall
  · cases early.2.1
  · obtain ⟨stage⟩ := stagedCall
    obtain ⟨work, attemptPaid, _, transported⟩ := producer_backward_transport stage.projection.owner
      target limit rhs afterRhs endpoint afterEndpoint staged stage.stageBack stage.called
    have pendingRetained :=
      (Navier.Verification.GuardedRun.factory_custody pending issued run runBack runFactory).1
    have pendingFactory' : PendingGuardedDelay.from_staged staged owner.manifest ⟨target, limit⟩ =
        ok (run.pending, pendingBack) := by rw [pendingRetained]; exact pendingFactory
    have runFactory' : GuardedRun.from_pending run.pending issued = ok (run, runBack) := by
      rw [pendingRetained]
      exact runFactory
    refine ⟨⟨actual, issued, charged, fuelPaid, staged, referenceBack, referenceCall,
      stage.projection, stage.stageBack, stage.called, pendingBack, pendingFactory', runBack,
      runFactory', work, attemptPaid, ?_⟩⟩
    rw [publicRestored, guardedRestored, stage.backward, transported]
    rfl

/-- A private-stage refusal retains its actual numerical debit and caller budgets. -/
structure Refused (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (refusal : GuardedBeginRefusal)
    (back : BeginReturned → GuardedEpisode) where
  actual : GuardedRun.begin owner target limit fuel rhs endpoint =
    ok (.Err refusal, back, afterRhs, afterEndpoint)
  issued : Fuel
  error : EpisodeError
  charged : Fuel.charge fuel = ok (true, issued)
  fuel_paid : issued.remaining.val + 1 = fuel.remaining.val
  refusal_kind : refusal = ⟨issued, .Episode error⟩
  referenceBack : StageReturned → ReferenceEpisode
  reference_call : ReferenceEpisode.stage_delay owner.episode target limit rhs endpoint =
    ok (.Err error, referenceBack, afterRhs, afterEndpoint)
  stage : StageCall owner.episode target limit rhs afterRhs endpoint afterEndpoint (.Err error) referenceBack
  debit : Nat
  debit_bounded : debit ≤ 1
  work : Std.U64
  attempt_paid : work.val + debit = owner.episode.simulation.budget.attempts.val
  custody : ∀ argument, back argument = retainAttempts owner work

/-- All three normal refusal branches are distinguished by the actual call path. -/
theorem begin_refusal_cases (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) (refusal : GuardedBeginRefusal)
    (back : BeginReturned → GuardedEpisode)
    (actual : GuardedRun.begin owner target limit fuel rhs endpoint =
      ok (.Err refusal, back, afterRhs, afterEndpoint)) :
    (fuel.remaining = 0#usize ∧ refusal = ⟨fuel, .FuelExhausted⟩ ∧
      afterRhs = rhs ∧ afterEndpoint = endpoint ∧ ∀ argument, back argument = owner) ∨
    (∃ issued, Fuel.charge fuel = ok (true, issued) ∧
      issued.remaining.val + 1 = fuel.remaining.val ∧
      U64.checked_add owner.episode.ordinal 1#u64 = none ∧
      refusal = ⟨issued, .Episode .Ordinal⟩ ∧ afterRhs = rhs ∧ afterEndpoint = endpoint ∧
      ∀ argument, back argument = owner) ∨
    Nonempty (Refused owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back) := by
  rcases begin_refused_wrapper owner target limit fuel rhs afterRhs endpoint afterEndpoint
      refusal back actual with empty | ⟨issued, error, guardedBack, charged, paid,
        refusalKind, guardedCall, publicRestored⟩
  · exact Or.inl empty
  · obtain ⟨referenceBack, referenceCall, guardedRestored⟩ :=
      guarded_refused_wrapper owner target limit rhs afterRhs endpoint afterEndpoint error
        guardedBack guardedCall
    rcases stage_delay_returned owner.episode target limit rhs afterRhs endpoint afterEndpoint
        (.Err error) referenceBack referenceCall with early | stagedCall
    · rcases early with ⟨overflow, sameError, sameRhs, sameEndpoint, restored⟩
      have errorEq : error = .Ordinal := by injection sameError
      subst error
      refine Or.inr (Or.inl ⟨issued, charged, paid, overflow, refusalKind,
        sameRhs, sameEndpoint, ?_⟩)
      intro argument
      rw [publicRestored, guardedRestored, restored]
    · obtain ⟨stage⟩ := stagedCall
      obtain ⟨debit, bounded, work, attemptPaid, restored⟩ :=
        Navier.Verification.EpisodeRefusal.stage_refused_custody stage.projection.owner target
          limit rhs afterRhs endpoint afterEndpoint error stage.stageBack stage.called
      refine Or.inr (Or.inr ⟨⟨actual, issued, error, charged, paid, refusalKind,
        referenceBack, referenceCall, stage, debit, bounded, work, attemptPaid, ?_⟩⟩)
      intro argument
      rw [publicRestored, guardedRestored, stage.backward, restored]
      rfl

section Refusal

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {refusal : GuardedBeginRefusal} {back : BeginReturned → GuardedEpisode}
variable (refused : Refused owner target limit fuel rhs afterRhs endpoint afterEndpoint refusal back)
include refused

theorem Refused.fuel_retained : refusal.fuel = refused.issued :=
  congrArg GuardedBeginRefusal.fuel refused.refusal_kind

theorem Refused.begin_debit : refusal.fuel.remaining.val + 1 = fuel.remaining.val := by
  rw [refused.fuel_retained]
  exact refused.fuel_paid

theorem Refused.debit_cases : refused.debit = 0 ∨ refused.debit = 1 := by
  have bounded := refused.debit_bounded
  omega

theorem Refused.state_retained (argument : BeginReturned) :
    (back argument).episode.simulation.state = owner.episode.simulation.state := by
  rw [refused.custody]
  rfl

theorem Refused.accepted_retained (argument : BeginReturned) :
    (back argument).episode.simulation.budget.accepted = owner.episode.simulation.budget.accepted := by
  rw [refused.custody]
  rfl

end Refusal

section Successful

variable {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
variable {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
variable {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
variable (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
include success

theorem Success.fuel_retained : run.fuel = success.issued :=
  (Navier.Verification.GuardedRun.factory_custody run.pending success.issued run
    success.runBack success.run_factory).2

theorem Success.pending_custody :
    run.pending = ⟨success.staged, owner.manifest, ⟨target, limit⟩, .NeedsAnalysis⟩ :=
  (pending_from_staged_custody success.staged owner.manifest ⟨target, limit⟩ run.pending
    success.pendingBack success.pending_factory).1

theorem Success.initial_history : History success.staged owner.manifest ⟨target, limit⟩ run.pending :=
  .initial run.pending success.pendingBack success.pending_factory

theorem Success.initial_charged_history :
    ChargedHistory success.staged owner.manifest ⟨target, limit⟩ success.issued
      run.pending run.fuel {} := by
  rw [success.fuel_retained]
  exact .initial run.pending success.pendingBack success.pending_factory

theorem Success.invariant (bounded : owner.manifest.count.val ≤ 64) :
    Invariant success.staged owner.manifest ⟨target, limit⟩ run.pending :=
  factory_invariant success.projection.owner target limit rhs afterRhs endpoint afterEndpoint
    success.staged success.stageBack owner.manifest ⟨target, limit⟩ run.pending success.pendingBack
    bounded success.produced success.pending_factory

theorem Success.begin_debit : run.fuel.remaining.val + 1 = fuel.remaining.val := by
  rw [success.fuel_retained]
  exact success.fuel_paid

/-- Cancellation returns the retained call remainder and the actual original owner frame. -/
theorem Success.cancel (returned : Fuel) (restored : GuardedRun)
    (canceled : GuardedRun.cancel run = ok (returned, restored)) :
    returned.remaining.val + 1 = fuel.remaining.val ∧
      back (.Ok restored) = retainAttempts owner success.work := by
  obtain ⟨sameFuel, sameRun⟩ := Navier.Verification.GuardedRun.cancel_custody run restored returned canceled
  rw [sameFuel, sameRun]
  exact ⟨success.begin_debit, success.custody⟩

/-- The accepted public runner starts from the actual post-begin issued history. -/
theorem Success.run_total (bounded : owner.manifest.count.val ≤ 64)
    (instructions : Slice GuardedRunInstruction) (polygon : PolygonBudget)
    (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (count_bounded : instructions.val.length ≤ 256)
    (inputs : Navier.Verification.GuardedRunExecution.SliceFuelReachableInputs instructions run.fuel) :
    ∃ returned,
      GuardedRun.run run instructions polygon capture guards = ok returned ∧
      Navier.Verification.GuardedRunExecution.WrapperPost success.staged owner.manifest
        ⟨target, limit⟩ success.issued run ⟨polygon, capture, guards⟩ {} returned ∧
      (let (outcome, runBack, _, _, _) := returned
       ∃ totals,
         Navier.Verification.GuardedRunExecution.OutcomeLedger success.staged owner.manifest
           ⟨target, limit⟩ success.issued totals outcome ∧
         (Navier.Verification.GuardedRunExecution.outcomeFuel outcome).remaining.val +
           1 + totals.calls = fuel.remaining.val ∧
         back (.Ok (runBack outcome)) = retainAttempts owner success.work) := by
  obtain ⟨returned, called, post⟩ := Navier.Verification.GuardedRunExecution.run_total
    success.projection.owner target limit rhs afterRhs endpoint afterEndpoint success.staged
    success.stageBack owner.manifest ⟨target, limit⟩ bounded success.produced run instructions
    polygon capture guards success.issued {} count_bounded success.initial_charged_history inputs
  refine ⟨returned, called, post, ?_⟩
  rcases returned with ⟨outcome, runBack, afterPolygon, afterCapture, afterGuards⟩
  obtain ⟨totals, ledger, counted, _, _, custody⟩ := post
  refine ⟨totals, ledger, ?_, ?_⟩
  · have retained := counted.fuel
    have paid := success.fuel_paid
    omega
  · rw [custody]
    exact success.custody

/-- Oversized batches preserve the initial history and spend no helper fuel. -/
theorem Success.run_oversized (instructions : Slice GuardedRunInstruction)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (guards : CellGuardBudget)
    (oversized : 256 < instructions.val.length) :
    ∃ runBack,
      GuardedRun.run run instructions polygon capture guards =
        ok (.Refused run (.Size instructions.len), runBack, polygon, capture, guards) ∧
      ChargedHistory success.staged owner.manifest ⟨target, limit⟩ success.issued
        run.pending run.fuel {} ∧
      run.fuel.remaining.val + 1 = fuel.remaining.val ∧
      back (.Ok (runBack (.Refused run (.Size instructions.len)))) = retainAttempts owner success.work := by
  obtain ⟨runBack, called, restored⟩ :=
    Navier.Verification.GuardedRunExecution.run_oversized run instructions polygon capture guards oversized
  exact ⟨runBack, called, success.initial_charged_history, success.begin_debit,
    by rw [restored]; exact success.custody⟩

/-- Later cancellation preserves cumulative helper accounting and the initial begin debit. -/
theorem Success.cancel_after_history (bounded : owner.manifest.count.val ≤ 64)
    (remaining : Fuel) (pending : PendingGuardedDelay) (totals : Totals)
    (retained restored : GuardedRun) (factoryBack : GuardedRun → PendingGuardedDelay)
    (returned : Fuel)
    (history : ChargedHistory success.staged owner.manifest ⟨target, limit⟩ success.issued
      pending remaining totals)
    (factory : GuardedRun.from_pending pending remaining = ok (retained, factoryBack))
    (canceled : GuardedRun.cancel retained = ok (returned, restored)) :
    Accounting success.issued returned totals owner.manifest ∧
      returned.remaining.val + 1 + totals.calls = fuel.remaining.val ∧
      factoryBack restored = pending := by
  obtain ⟨counted, custody⟩ := GuardedRunAccounting.cancel_retains_accounting
    success.projection.owner target limit rhs afterRhs endpoint afterEndpoint success.staged
    success.stageBack owner.manifest ⟨target, limit⟩ bounded success.produced success.issued
    remaining pending totals retained restored factoryBack returned history factory canceled
  refine ⟨counted, ?_, custody⟩
  have retainedFuel := counted.fuel
  have beginPaid := success.fuel_paid
  omega

end Successful

end Navier.Verification.GuardedRunBegin
