import Navier.Verification.PacketDelayTotality
import Navier.Verification.EpisodeEndpoint
import Navier.Endpoint.AcquisitionProgress

/-! Actual private staging returns from source admission and reached native leaf
returns. Numerical refusal, history capacity and packet checks remain typed results. -/
namespace Navier.Verification.EpisodeDelayTotality

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.Verification.EpisodeProducer
open Navier.Verification.PacketDelayTotality

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private theorem normal_bind_congr {α β γ : Type} (first : Result α)
    (left : α → Result β) (right : α → Result γ)
    (same : ∀ value, (∃ returned, left value = ok returned) ↔ ∃ returned, right value = ok returned) :
    (∃ returned, (first >>= left) = ok returned) ↔ ∃ returned, (first >>= right) = ok returned := by
  cases first with
  | fail error => constructor <;> rintro ⟨returned, impossible⟩ <;> cases impossible
  | div => constructor <;> rintro ⟨returned, impossible⟩ <;> cases impossible
  | ok value => exact same value

private theorem capture_shared [NavierSource.PublicTypes] (source candidate : Slice F64) :
    periodic.endpoint.capture source candidate =
      NavierEndpointCallerSource.periodic.endpoint.capture source candidate := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do goal.applyRfl; pure []

private theorem finite_shared [NavierSource.PublicTypes] (value : F64) :
    periodic.endpoint.finite value = NavierEndpointCallerSource.periodic.endpoint.finite value := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do goal.applyRfl; pure []

private theorem operator_shared (source : Slice reference.operations.FiniteBinary64)
    (right left : reference.operations.FiniteBinary64) :
    reference.transport.periodic.Periodic.new source right left =
      NavierEndpointCallerSource.reference.transport.periodic.Periodic.new source right left := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do goal.applyRfl; pure []

private theorem integer_assessment_shared (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit rhs endpoint =
      NavierEndpointCallerSource.reference.transport.periodic.Periodic.assess_endpoint
        model candidate duration limit rhs endpoint := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do goal.applyRfl; pure []

/-- Normality includes both nominal refusal enums, not only the shared successful report. -/
theorem assessment_normal_shared [NavierSource.PublicTypes]
    (model : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    (∃ returned, periodic.PeriodicTransport.assess_endpoint model source candidate duration limit rhs endpoint = ok returned) ↔
    ∃ returned, NavierEndpointCallerSource.periodic.PeriodicTransport.assess_endpoint
      model source candidate duration limit rhs endpoint = ok returned := by
  unfold periodic.PeriodicTransport.assess_endpoint
    NavierEndpointCallerSource.periodic.PeriodicTransport.assess_endpoint
    periodic.endpoint.assess NavierEndpointCallerSource.periodic.endpoint.assess
  simp only [capture_shared, finite_shared, operator_shared, integer_assessment_shared]
  split_ifs
  all_goals try { exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩ }
  apply normal_bind_congr
  intro captured
  cases captured with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | Ok pair =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨source_words, candidate_words⟩ := pair
    apply normal_bind_congr
    intro right
    cases right with
    | Err error =>
      simp! only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.IntoFrom.into,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        bind_tc_ok]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    | Ok right =>
      simp! only [bind_tc_ok]
      apply normal_bind_congr
      intro left
      cases left with
      | Err error =>
        simp! only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.IntoFrom.into,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
          NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
          NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
          bind_tc_ok]
        exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
      | Ok left =>
        simp! only [bind_tc_ok]
        apply normal_bind_congr
        intro source_slice
        apply normal_bind_congr
        intro admitted
        cases admitted with
        | Err error => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
        | Ok admitted =>
          apply normal_bind_congr
          intro candidate_slice
          apply normal_bind_congr
          rintro ⟨assessed, reachedRhs, reachedEndpoint⟩
          cases assessed <;> exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

/-- Only native effects that the emitted preflight and delay credits can reach. -/
structure NativeReturns (owner : AuditedDelayOwner) (target : F64) : Prop where
  duration : ∃ elapsed, hybrid.interval.duration_between owner.state.time target = ok elapsed
  build : ∀ span, hybrid.interval.DelayInterval.new owner.state.time target = ok (.Ok span) →
    ∀ duration, reference.duration.Duration.from_bits span.duration.bits = ok (.Ok duration) →
      ¬owner.model.cells > 64#usize → owner.budget.accepted ≠ 0#u64 → owner.budget.attempts ≠ 0#u64 →
        ∃ decision, delay.DelayBuilder.build ⟨owner.model, owner.initial_inventory, owner.tolerance, span⟩
          owner.state = ok decision

theorem interval_total (owner : AuditedDelayOwner) (target : F64) (native : NativeReturns owner target) :
    ∃ decision, hybrid.interval.DelayInterval.new owner.state.time target = ok decision := by
  obtain ⟨elapsed, actual⟩ := native.duration
  simp! only [hybrid.interval.DelayInterval.new, actual, hybrid.interval.DelayInterval.admit,
    hybrid.horizon.Horizon.new, core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, lift, bind_tc_ok]
  split_ifs <;> simp! only [hybrid.horizon.Horizon.value, bind_tc_ok] <;> exact ⟨_, rfl⟩

omit [NavierSource.PublicOperations] in
theorem assess_total (prepared : PreparedDelay State Acceptance) (model : periodic.PeriodicTransport)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (duration_valid : Duration.Valid duration) (limit_valid : EndpointLimits.Valid limit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned, assess_prepared prepared model duration limit rhs endpoint = ok returned := by
  obtain ⟨decision, next, final, called⟩ := EndpointAcquisition.assess_total model
    (alloc.vec.Vec.deref prepared.state.dissolved) (alloc.vec.Vec.deref prepared.candidate.dissolved)
    duration limit duration_valid limit_valid rhs endpoint
  obtain ⟨⟨decision, next, final⟩, called⟩ := (assessment_normal_shared model _ _ duration limit rhs endpoint).mpr ⟨_, called⟩
  unfold assess_prepared
  simp! only [called, bind_tc_ok]
  cases decision <;> exact ⟨_, rfl⟩

theorem prepare_total (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (limit_valid : EndpointLimits.Valid limit) (native : NativeReturns owner target)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned, AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint = ok returned := by
  obtain ⟨decision, interval_call⟩ := interval_total owner target native
  unfold AuditedDelayOwner.prepare_until_audited
  rw [interval_call, bind_tc_ok]
  cases decision with
  | Err error => exact ⟨_, rfl⟩
  | Ok span =>
    simp! only [hybrid.interval.DelayInterval.impl.duration, core.f64.F64.to_bits,
      NavierSource.core.f64.F64.to_bits, bind_tc_ok]
    obtain ⟨decision, admitted_time, duration_valid⟩ := spec_imp_exists (Duration.from_bits_spec span.duration.bits)
    rw [← Navier.Verification.EpisodeEndpoint.duration_shared] at admitted_time
    rw [admitted_time, bind_tc_ok]
    cases decision with
    | Err error => exact ⟨_, rfl⟩
    | Ok duration =>
      simp! only [periodic.PeriodicTransport.impl.cells, bind_tc_ok]
      by_cases high : owner.model.cells > 64#usize
      · simp! only [if_pos high, core.convert.IntoFrom.into,
          AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError,
          AuditedDelayError.Insts.CoreConvertFromEndpointAssessmentError.from, bind_tc_ok]
        exact ⟨_, rfl⟩
      rw [if_neg high]
      have prepared_total : ∃ returned, preparation.prepare_delay Build owner.state owner.budget
          (owner.model, owner.initial_inventory, owner.tolerance, span) = ok returned := by
        change ∃ returned, NavierSource.hybrid.preparation.prepare_delay Build owner.state owner.budget
          (owner.model, owner.initial_inventory, owner.tolerance, span) = ok returned
        rw [Preparation.ordinary_outcome_iff]
        by_cases accepted : owner.budget.accepted = 0#u64
        · exact Or.inl accepted
        by_cases attempts : owner.budget.attempts = 0#u64
        · exact Or.inr (Or.inl attempts)
        exact Or.inr (Or.inr (native.build span interval_call duration admitted_time high accepted attempts))
      obtain ⟨⟨decision, prepareBack⟩, prepared_call⟩ := prepared_total
      simp! only [prepared_call, bind_tc_ok]
      cases decision with
      | Err error => cases error with
        | Budget refusal => cases refusal <;> exact ⟨_, rfl⟩
        | Build error => exact ⟨_, rfl⟩
      | Ok prepared =>
        obtain ⟨⟨decision, auditBack, next, final⟩, assessed⟩ := assess_total prepared owner.model duration limit
          duration_valid.2 limit_valid rhs endpoint
        simp! only [assessed, bind_tc_ok]
        exact ⟨_, rfl⟩

/-- Successful audit supplies the candidate shape before either history or next capture. -/
theorem prepared_inputs (owner : AuditedDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (prepared : PreparedAuditedDelay) (back : AuditedReturned → AuditedDelayOwner)
    (actual : AuditedDelayOwner.prepare_until_audited owner target limit rhs endpoint =
      ok (.Ok prepared, back, afterRhs, afterEndpoint)) :
    Duration.Valid prepared.assessment.duration ∧
      prepared.prepared.candidate.dissolved.val.length = owner.state.dissolved.val.length := by
  obtain ⟨_, _, _, _, _, _, span, duration, _, decoded, _, assessed⟩ :=
    audited_success_custody owner target limit rhs afterRhs endpoint afterEndpoint prepared back actual
  have canonical := (Navier.Verification.EpisodeEndpoint.assessment_success_shared owner.model _ _
    duration limit rhs afterRhs endpoint afterEndpoint prepared.assessment).mp assessed
  obtain ⟨acquired⟩ := EndpointAcquisition.returned _ _ _ _ _ _ _ _ _ _ canonical
  have arithmetic_called := acquired.called
  rw [EndpointCapture.assessment_shared] at arithmetic_called
  obtain ⟨report⟩ := OwnedEndpoint.returned _ _ _ _ _ _ _ _ _ arithmetic_called
  have valid := Duration.from_bits_spec span.duration.bits
  rw [Navier.Verification.EpisodeEndpoint.duration_shared] at decoded
  simp only [decoded, spec_ok] at valid
  refine ⟨?_, acquired.candidate_length.trans acquired.source_length.symm⟩
  rw [report.report_eq]
  exact valid.2

structure Inputs (owner : EpisodeDelayOwner) : Prop where
  bounded : owner.origin.cells.val ≤ 64
  source_shape : owner.origin.cells.val ≤ owner.physical.state.dissolved.val.length
  motion : MotionInputs owner.motion

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem elapsed_clone (value : reference.history.ElapsedTime) :
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone value = ok value := by
  have register_clone : reference.Register.Insts.CoreCloneClone.clone value = ok value := clone_spec _
  simp! only [reference.history.ElapsedTime.Insts.CoreCloneClone.clone, register_clone, bind_tc_ok]

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
private theorem status_clone (value : EpisodePacketStatus) :
    EpisodePacketStatus.Insts.CoreCloneClone.clone value = ok value := by
  have register_clone {width : Std.Usize} (register : reference.Register width) :
      reference.Register.Insts.CoreCloneClone.clone register = ok register := clone_spec _
  cases value <;> simp! only [EpisodePacketStatus.Insts.CoreCloneClone.clone,
    reference.history.PositionRadius.Insts.CoreCloneClone.clone,
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone, register_clone,
    core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

theorem stage_total (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (inputs : Inputs owner) (limit_valid : EndpointLimits.Valid limit)
    (native : NativeReturns owner.physical target)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    ∃ returned, EpisodeDelayOwner.stage owner target limit rhs endpoint = ok returned := by
  obtain ⟨source, source_call, captured⟩ := spec_imp_exists (capture_spec
    ⟨owner.physical.state, owner.origin, owner.radius, owner.elapsed, owner.ordinal.current,
      owner.packet, owner.physical.budget, owner.actions, owner.marking⟩ inputs.bounded inputs.source_shape)
  obtain ⟨⟨decision, prepareBack, afterRhs, afterEndpoint⟩, prepared_call⟩ :=
    prepare_total owner.physical target limit limit_valid native rhs endpoint
  unfold EpisodeDelayOwner.stage
  simp! only [source_call, State.impl.particle, prepared_call, bind_tc_ok]
  cases decision with
  | Err error => exact ⟨_, rfl⟩
  | Ok prepared =>
    obtain ⟨duration_valid, candidate_shape⟩ := prepared_inputs owner.physical target limit rhs afterRhs
      endpoint afterEndpoint prepared prepareBack prepared_call
    obtain ⟨work, paid, positive, _⟩ := audited_success_custody owner.physical target limit rhs afterRhs
      endpoint afterEndpoint prepared prepareBack prepared_call
    have source_positive : 0 < source.delays.attempts.val := by
      rw [captured.delays]
      change 0 < owner.physical.budget.attempts.val
      omega
    obtain ⟨attempts, attempt_call, _⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := source.delays.attempts) (y := 1#u64) (by scalar_tac))
    obtain ⟨accepted, accepted_call, _⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := prepared.prepared.remaining) (y := 1#u64) (by scalar_tac))
    have committed_call : PreparedAuditedDelay.committed_delays prepared = ok accepted := accepted_call
    have snapshot_total (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
        (packet : EpisodePacketStatus) :
        ∃ snapshot, NextDelayLedger.snapshot ⟨radius, elapsed, owner.ordinal.next, packet⟩ owner.origin
          prepared.prepared.candidate ⟨attempts, accepted⟩ source.actions source.marking = ok snapshot := by
      obtain ⟨snapshot, called, _⟩ := spec_imp_exists (next_snapshot_spec
        ⟨radius, elapsed, owner.ordinal.next, packet⟩ owner.origin prepared.prepared.candidate
        ⟨attempts, accepted⟩ source.actions source.marking inputs.bounded
        (by rw [candidate_shape]; exact inputs.source_shape))
      exact ⟨snapshot, called⟩
    obtain ⟨radius, radius_call, _⟩ := spec_imp_exists
      (HistoryDelay.amount_after_delay_spec owner.radius prepared.assessment.numerator)
    have radius_call' : reference.history.delay.AmountRadius.after_delay owner.radius prepared.assessment.numerator = ok radius := radius_call
    simp! only [PreparedAuditedDelay.impl.assessment,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.numerator, radius_call', bind_tc_ok]
    cases radius with
    | Err error => exact ⟨_, rfl⟩
    | Ok radius =>
      obtain ⟨elapsed, elapsed_call, _⟩ := spec_imp_exists
        (HistoryDelay.elapsed_after_delay_spec owner.elapsed prepared.assessment.duration duration_valid)
      have elapsed_call' : reference.history.delay.ElapsedTime.after_delay owner.elapsed prepared.assessment.duration = ok elapsed := elapsed_call
      simp! only [elapsed_call', bind_tc_ok]
      cases elapsed with
      | Err error => exact ⟨_, rfl⟩
      | Ok elapsed =>
        simp! only [PreparedAuditedDelay.candidate, PreparedDelay.impl.candidate, State.impl.particle, bind_tc_ok]
        cases status : owner.packet with
        | Present position =>
          cases source_packet : owner.physical.state.particle with
          | none => exact ⟨_, rfl⟩
          | some sourcePacket =>
            cases candidate_packet : prepared.prepared.candidate.particle with
            | none => exact ⟨_, rfl⟩
            | some candidatePacket =>
              cases origin_packet : owner.origin.packet with
              | none => exact ⟨_, rfl⟩
              | some pair =>
                obtain ⟨initial, stock⟩ := pair
                simp! only [core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, bind_tc_ok]
                split
                · exact ⟨_, rfl⟩
                · split
                  · exact ⟨_, rfl⟩
                  · obtain ⟨positionResult, position_call, _⟩ := spec_imp_exists
                      (after_delay_total position owner.motion sourcePacket.position.bits candidatePacket.position.bits
                        prepared.assessment.duration inputs.motion duration_valid)
                    simp! only [position_call, bind_tc_ok]
                    cases positionResult with
                    | Err error => exact ⟨_, rfl⟩
                    | Ok updated =>
                      obtain ⟨snapshot, snapshot_call⟩ := snapshot_total radius elapsed (.Present updated)
                      simp! only [attempt_call, committed_call, snapshot_call, bind_tc_ok]
                      exact ⟨_, rfl⟩
        | Released releasedTime releasedOrdinal =>
          cases owner.physical.state.particle <;> simp! only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte]
          · cases prepared.prepared.candidate.particle <;> simp! only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨snapshot, snapshot_call⟩ := snapshot_total radius elapsed (.Released releasedTime releasedOrdinal)
              simp! only [status_clone, elapsed_clone, core.clone.impls.CloneU64.clone, lift, attempt_call, committed_call, snapshot_call, bind_tc_ok]
              exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        | InitiallyAbsent =>
          cases owner.physical.state.particle <;> simp! only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte]
          · cases prepared.prepared.candidate.particle <;> simp! only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨snapshot, snapshot_call⟩ := snapshot_total radius elapsed .InitiallyAbsent
              simp! only [status_clone, elapsed_clone, core.clone.impls.CloneU64.clone, lift, attempt_call, committed_call, snapshot_call, bind_tc_ok]
              exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩

end Navier.Verification.EpisodeDelayTotality
