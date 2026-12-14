import Navier.Verification.GuardedRunCallerRegressions
import Navier.Verification.GuardedRunCallerWorkAccounting

/-! Regressions distinguish admitted normality from successful begin and exercise
skipped effects, typed refusals and structural admission of the returned owner. -/
namespace Navier.Verification.GuardedRunTotalityRegressions

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.history
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.Verification.EpisodeProducer
open Navier.Verification.PacketDelayTotality
open Navier.Verification.GuardedRunBegin
open Navier.Verification.GuardedRunBeginTotality
open Navier.Verification.GuardedRunCaller

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 16384

theorem outside_circle_refuses (motion : CircleMotion) (word : Std.U64) (quantity : HistoryQuantity)
    (value : binary64.Nonnegative)
    (decoded : reference.history.nonnegative word quantity = ok (.Ok value))
    (outside : denote motion.length ≤ scaledMagnitude value) :
    CircleMotion.position motion word quantity = ok (.Err (.OutsideCircle quantity)) := by
  have valid := nonnegative_total word quantity
  simp only [decoded, spec_ok] at valid
  have fits : scaledMagnitude value < radix ^ 33 :=
    (magnitude_bound value valid).trans (by
      change 2 ^ 2098 < (2 ^ 64) ^ 33
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide))
  obtain ⟨position, position_call, exact_position⟩ := ReleaseTiming.decoded_success 33#usize value quantity
    (by decide) fits
  have position_call' : reference.history.decoded 33#usize value quantity = ok (.Ok position) := position_call
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec position motion.length)
  have compared' : reference.Register.compare position motion.length = ok order := compared
  unfold CircleMotion.position
  simp! only [decoded, position_call', core.result.Result.Insts.CoreOpsTry.branch, compared', bind_tc_ok]
  change Ordered (denote position) (denote motion.length) order at ordered
  cases order with
  | lt => simp only [Ordered] at ordered; omega
  | eq => rfl
  | gt => rfl

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

theorem zero_fuel_needs_no_stage_inputs (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (empty : fuel.remaining = 0#usize)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    BeginInputs owner target limit fuel ∧
      GuardedRun.begin owner target limit fuel rhs endpoint =
        ok (.Err ⟨fuel, .FuelExhausted⟩, fun _ => owner, rhs, endpoint) := by
  exact ⟨⟨fun available _ => False.elim (available empty), fun available _ => False.elim (available empty)⟩,
    begin_zero_fuel owner target limit fuel rhs endpoint empty⟩

theorem ordinal_overflow_needs_no_stage_inputs (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (overflow : U64.checked_add owner.episode.ordinal 1#u64 = none)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    BeginInputs owner target limit fuel ∧
      ∃ returned back afterRhs afterEndpoint, GuardedRun.begin owner target limit fuel rhs endpoint =
        ok (returned, back, afterRhs, afterEndpoint) := by
  have inputs : BeginInputs owner target limit fuel :=
    ⟨fun _ successor => False.elim (successor overflow), fun _ successor => False.elim (successor overflow)⟩
  exact ⟨inputs, begin_total owner target limit fuel inputs rhs endpoint⟩

theorem empty_delay_budgets_skip_builder (owner : AuditedDelayOwner) (target : F64)
    (empty : owner.budget.accepted = 0#u64 ∨ owner.budget.attempts = 0#u64)
    (duration : ∃ elapsed, hybrid.interval.duration_between owner.state.time target = ok elapsed) :
    Navier.Verification.EpisodeDelayTotality.NativeReturns owner target := by
  refine ⟨duration, ?_⟩
  intro span interval time decoded bounded accepted attempts
  rcases empty with empty | empty
  · exact False.elim (accepted empty)
  · exact False.elim (attempts empty)

theorem empty_accepted_refuses_before_builder (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (span : hybrid.interval.DelayInterval) (duration : reference.duration.Duration)
    (interval : hybrid.interval.DelayInterval.new owner.state.time target = ok (.Ok span))
    (decoded : reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration))
    (bounded : ¬owner.model.cells > 64#usize) (empty : owner.budget.accepted = 0#u64) :
    AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Err (.Preparation .Delays), fun _ => owner, rhs, endpoint) := by
  have prepared : preparation.prepare_delay Build owner.state owner.budget
      (owner.model, owner.initial_inventory, owner.tolerance, span) =
      ok (.Err (.Budget .Delays), fun _ => (owner.state, owner.budget)) :=
    Preparation.no_delays Build owner.state owner.budget _ empty
  simp! only [AuditedDelayOwner.prepare_until_audited, interval, hybrid.interval.DelayInterval.impl.duration,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, decoded, periodic.PeriodicTransport.impl.cells,
    bounded, ↓reduceIte, prepared, HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from,
    core.convert.IntoFrom.into, HybridError.Insts.CoreConvertFromDelayRefusal,
    HybridError.Insts.CoreConvertFromDelayRefusal.from, bind_tc_ok]
  rfl

theorem empty_attempts_refuse_before_builder (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (span : hybrid.interval.DelayInterval) (duration : reference.duration.Duration)
    (interval : hybrid.interval.DelayInterval.new owner.state.time target = ok (.Ok span))
    (decoded : reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration))
    (bounded : ¬owner.model.cells > 64#usize) (accepted : owner.budget.accepted ≠ 0#u64)
    (empty : owner.budget.attempts = 0#u64) :
    AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Err (.Preparation .Attempts), fun _ => owner, rhs, endpoint) := by
  have prepared : preparation.prepare_delay Build owner.state owner.budget
      (owner.model, owner.initial_inventory, owner.tolerance, span) =
      ok (.Err (.Budget .Attempts), fun _ => (owner.state, owner.budget)) :=
    Preparation.no_attempts Build owner.state owner.budget _ accepted empty
  simp! only [AuditedDelayOwner.prepare_until_audited, interval, hybrid.interval.DelayInterval.impl.duration,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, decoded, periodic.PeriodicTransport.impl.cells,
    bounded, ↓reduceIte, prepared, HybridError.Insts.CoreConvertFromPreparationErrorHybridError.from,
    core.convert.IntoFrom.into, HybridError.Insts.CoreConvertFromDelayRefusal,
    HybridError.Insts.CoreConvertFromDelayRefusal.from, bind_tc_ok]
  rfl

omit [NavierSource.PublicOperations] in
theorem malformed_candidate_assessment_refuses (prepared : PreparedDelay State Acceptance)
    (model : periodic.PeriodicTransport) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (low : ¬model.cells < 3#usize) (high : ¬model.cells > 64#usize)
    (source_shape : Slice.len (alloc.vec.Vec.deref prepared.state.dissolved) = model.cells)
    (malformed : Slice.len (alloc.vec.Vec.deref prepared.candidate.dissolved) ≠ model.cells) :
    assess_prepared prepared model duration limit rhs endpoint =
      ok (.Err (.Assessment (.Numerical (.Shape model.cells
        (Slice.len (alloc.vec.Vec.deref prepared.candidate.dissolved))))), fun _ => prepared, rhs, endpoint) := by
  simp! only [assess_prepared, periodic.PeriodicTransport.assess_endpoint, periodic.endpoint.assess,
    low, high, source_shape, malformed, bne_self_eq_false, bne_iff_ne, Bool.false_eq_true, ↓reduceIte,
    core.convert.IntoFrom.into, periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
    periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from, bind_tc_ok]
  rw [if_pos malformed]
  rfl

theorem builder_refusal_is_normal (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget)
    (span : hybrid.interval.DelayInterval) (duration : reference.duration.Duration) (error : HybridError)
    (bounded_source : owner.origin.cells.val ≤ 64)
    (source_shape : owner.origin.cells.val ≤ owner.physical.state.dissolved.val.length)
    (interval : hybrid.interval.DelayInterval.new owner.physical.state.time target = ok (.Ok span))
    (decoded : reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration))
    (bounded : ¬owner.physical.model.cells > 64#usize)
    (accepted : 0 < owner.physical.budget.accepted.val) (attempts : 0 < owner.physical.budget.attempts.val)
    (built : delay.DelayBuilder.build ⟨owner.physical.model, owner.physical.initial_inventory,
      owner.physical.tolerance, span⟩ owner.physical.state = ok (.Err error)) :
    ∃ work : Std.U64, work.val + 1 = owner.physical.budget.attempts.val ∧
      EpisodeDelayOwner.stage owner target limit rhs endpoint =
        ok (.Err (.Delay (.Preparation error)), fun _ => { owner with physical := {
          owner.physical with budget := { owner.physical.budget with attempts := work } } }, rhs, endpoint) := by
  obtain ⟨snapshot, captured, _⟩ := spec_imp_exists (capture_spec
    ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed, owner.ordinal.current,
      owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ bounded_source source_shape)
  exact Navier.Verification.EpisodeRefusal.build_refusal_return owner target limit rhs endpoint snapshot
    span duration error captured interval decoded bounded accepted attempts built

theorem history_capacity_refuses (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (prepared : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (bounded : owner.origin.cells.val ≤ 64)
    (shape : owner.origin.cells.val ≤ owner.physical.state.dissolved.val.length)
    (prepared_call : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
      ok (.Ok prepared, back, afterRhs, afterEndpoint))
    (exhausted : radix ^ 132 ≤ denote owner.radius + denote prepared.assessment.numerator) :
    ∃ restored, EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Err (.History (.Capacity .FieldAmount)), restored, afterRhs, afterEndpoint) := by
  obtain ⟨source, captured, _⟩ := spec_imp_exists (capture_spec
    ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed, owner.ordinal.current,
      owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ bounded shape)
  have refused : reference.history.delay.AmountRadius.after_delay owner.radius prepared.assessment.numerator =
      ok (.Err (.Capacity .FieldAmount)) := HistoryDelay.amount_after_delay_refusal _ _ exhausted
  simp! only [EpisodeDelayOwner.stage, captured, State.impl.particle, prepared_call,
    PreparedAuditedDelay.impl.assessment,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.numerator, refused, bind_tc_ok]
  exact ⟨_, rfl⟩

theorem packet_stock_mismatch_refuses (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (prepared : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (position : PositionRadius) (sourcePacket candidatePacket : Particle) (initial stock : Std.U64)
    (bounded : owner.origin.cells.val ≤ 64)
    (shape : owner.origin.cells.val ≤ owner.physical.state.dissolved.val.length)
    (prepared_call : AuditedDelayOwner.prepare_until_audited owner.physical target limit rhs endpoint =
      ok (.Ok prepared, back, afterRhs, afterEndpoint))
    (status : owner.packet = .Present position)
    (source_packet : owner.physical.state.particle = some sourcePacket)
    (candidate_packet : prepared.prepared.candidate.particle = some candidatePacket)
    (origin_packet : owner.origin.packet = some (initial, stock))
    (mismatch : sourcePacket.salt_amount.bits ≠ stock)
    (amount_fits : denote owner.radius + denote prepared.assessment.numerator < radix ^ 132)
    (elapsed_fits : denote owner.elapsed + Word.magnitude prepared.assessment.duration.bits < radix ^ 34) :
    ∃ restored, EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Err .Packet, restored, afterRhs, afterEndpoint) := by
  obtain ⟨source, captured, _⟩ := spec_imp_exists (capture_spec
    ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed, owner.ordinal.current,
      owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ bounded shape)
  obtain ⟨time_valid, _⟩ := Navier.Verification.EpisodeDelayTotality.prepared_inputs owner.physical target limit
    rhs afterRhs endpoint afterEndpoint prepared back prepared_call
  obtain ⟨radius, radius_call, _⟩ := HistoryDelay.amount_after_delay_success owner.radius prepared.assessment.numerator amount_fits
  obtain ⟨elapsed, elapsed_call, _⟩ := HistoryDelay.elapsed_after_delay_success owner.elapsed prepared.assessment.duration time_valid elapsed_fits
  have radius_call' : reference.history.delay.AmountRadius.after_delay owner.radius prepared.assessment.numerator = ok (.Ok radius) := radius_call
  have elapsed_call' : reference.history.delay.ElapsedTime.after_delay owner.elapsed prepared.assessment.duration = ok (.Ok elapsed) := elapsed_call
  unfold EpisodeDelayOwner.stage
  rw [captured, bind_tc_ok]
  simp! only [State.impl.particle, prepared_call,
    PreparedAuditedDelay.impl.assessment,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.numerator,
    radius_call', elapsed_call', PreparedAuditedDelay.candidate, PreparedDelay.impl.candidate,
    status, source_packet, candidate_packet, origin_packet, core.f64.F64.to_bits,
    NavierSource.core.f64.F64.to_bits, bne_iff_ne, mismatch, ↓reduceIte, bind_tc_ok]
  rw [if_pos mismatch]
  exact ⟨_, rfl⟩

theorem audit_exhaustion_is_normal (owner : GuardedEpisode) (target : F64) (limit : EndpointLimit)
    (fuel : Fuel) (inputs : BeginInputs owner target limit fuel) (endpoint : EndpointBudget) :
    ∃ refusal back afterRhs afterEndpoint,
      GuardedRun.begin owner target limit fuel ⟨0#usize⟩ endpoint =
        ok (.Err refusal, back, afterRhs, afterEndpoint) ∧
      afterRhs.remaining = 0#usize ∧ afterEndpoint.remaining = endpoint.remaining := by
  obtain ⟨returned, back, afterRhs, afterEndpoint, actual⟩ := begin_total owner target limit fuel inputs ⟨0#usize⟩ endpoint
  obtain ⟨spent, balance, full⟩ := Navier.Verification.GuardedRunBeginWorkAccounting.begin_work owner target limit fuel
    ⟨0#usize⟩ afterRhs endpoint afterEndpoint returned back actual
  have paid := balance.rhs_paid
  change afterRhs.remaining.val + spent.rhs = 0 at paid
  have spent_none : spent = .none := by
    cases spent <;> simp only [Navier.Verification.GuardedRunBeginWorkAccounting.Spend.rhs] at paid <;> first | rfl | omega
  subst spent
  cases returned with
  | Ok run => cases full trivial
  | Err refusal =>
    refine ⟨refusal, back, afterRhs, afterEndpoint, actual, ?_, ?_⟩
    · simp only [Navier.Verification.GuardedRunBeginWorkAccounting.Spend.rhs] at paid
      scalar_tac
    · have endpointPaid := balance.endpoint_paid
      simp only [Navier.Verification.GuardedRunBeginWorkAccounting.Spend.endpointCredits] at endpointPaid
      scalar_tac

omit [NavierSource.PublicOperations] in
theorem canceled_owner_transport (owner : GuardedEpisode) (limit : EndpointLimit)
    (inputs : OwnerInputs owner limit) (work : Std.U64) :
    OwnerInputs (retainAttempts owner work) limit ∧
      (retainAttempts owner work).episode.simulation.state = owner.episode.simulation.state :=
  ⟨retained_owner_inputs owner limit inputs work, rfl⟩

theorem committed_owner_transport {owner : GuardedEpisode} {target : F64} {limit : EndpointLimit} {fuel : Fuel}
    {rhs afterRhs : reference.rhs.AuditBudget} {endpoint afterEndpoint : EndpointBudget}
    {run : GuardedRun} {back : BeginReturned → GuardedEpisode}
    (success : Success owner target limit fuel rhs afterRhs endpoint afterEndpoint run back)
    (inputs : OwnerInputs owner limit) :
    OwnerInputs (Navier.Verification.GuardedRunLifecycle.committedOwner owner success.staged) limit ∧
      (Navier.Verification.GuardedRunLifecycle.committedOwner owner success.staged).episode.simulation.state =
        success.staged.prepared.prepared.candidate :=
  ⟨committed_owner_inputs success inputs, rfl⟩

end Navier.Verification.GuardedRunTotalityRegressions
