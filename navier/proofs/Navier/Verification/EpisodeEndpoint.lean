import Navier.Verification.EpisodeProducer
import Navier.Endpoint.Acquisition
import Navier.Arithmetic.PolygonMeaning

/-! The actual private producer's endpoint report and persistent field ledger.
The canonical assessment bridge preserves generated bodies. Decoder origins are
derived for time and supplied for the private limit; no endpoint error is assumed.
Native effects, public owner construction and packet motion remain outer obligations.
-/

namespace Navier.Verification.EpisodeEndpoint

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode
open reference.transport.periodic.audit.endpoint
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Inventory
open Navier.Verification.EpisodeProducer
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def field (ring : Navier.Endpoint.Ring) (state : State) : Navier.Endpoint.State ring :=
  RhsAudit.storedField (Adapter.words (alloc.vec.Vec.deref state.dissolved)) ring.cells

private theorem bind_success_congr {α β γ : Type} (first : Result α)
    (left : α → Result β) (right : α → Result γ) (leftValue : β) (rightValue : γ)
    (same : ∀ input, left input = ok leftValue ↔ right input = ok rightValue) :
    (first >>= left) = ok leftValue ↔ (first >>= right) = ok rightValue := by
  cases first with
  | fail error => simp only [bind_tc_fail, reduceCtorEq]
  | div => simp only [bind_tc_div, reduceCtorEq]
  | ok input => simp only [bind_tc_ok]; exact same input

private theorem capture_shared [NavierSource.PublicTypes] (source candidate : Slice F64) :
    periodic.endpoint.capture source candidate =
      NavierEndpointCallerSource.periodic.endpoint.capture source candidate := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

private theorem finite_shared [NavierSource.PublicTypes] (value : F64) :
    periodic.endpoint.finite value = NavierEndpointCallerSource.periodic.endpoint.finite value := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

private theorem operator_shared (source : Slice reference.operations.FiniteBinary64)
    (right left : reference.operations.FiniteBinary64) :
    reference.transport.periodic.Periodic.new source right left =
      NavierEndpointCallerSource.reference.transport.periodic.Periodic.new source right left := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

private theorem integer_assessment_shared (model : reference.transport.periodic.Periodic)
    (candidate : Slice Std.U64) (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs : reference.rhs.AuditBudget) (endpoint : EndpointBudget) :
    reference.transport.periodic.Periodic.assess_endpoint model candidate duration limit rhs endpoint =
      NavierEndpointCallerSource.reference.transport.periodic.Periodic.assess_endpoint
        model candidate duration limit rhs endpoint := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

/-- Nominal refusal enums differ; successful canonical calls retain identical reports and budgets. -/
theorem assessment_success_shared [NavierSource.PublicTypes]
    (model : periodic.PeriodicTransport) (source candidate : Slice F64)
    (duration : reference.duration.Duration) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (report : EndpointReport) :
    (periodic.PeriodicTransport.assess_endpoint model source candidate duration limit rhs endpoint =
      ok (.Ok report, afterRhs, afterEndpoint)) ↔
    (NavierEndpointCallerSource.periodic.PeriodicTransport.assess_endpoint
      model source candidate duration limit rhs endpoint = ok (.Ok report, afterRhs, afterEndpoint)) := by
  unfold periodic.PeriodicTransport.assess_endpoint
    NavierEndpointCallerSource.periodic.PeriodicTransport.assess_endpoint
    periodic.endpoint.assess NavierEndpointCallerSource.periodic.endpoint.assess
  simp only [capture_shared, finite_shared, operator_shared, integer_assessment_shared]
  split_ifs
  · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
  · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
  · constructor <;> intro impossible <;> cases impossible
  · constructor <;> intro impossible <;> cases impossible
  apply bind_success_congr
  intro captured
  cases captured with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.IntoFrom.into,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
      NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
      bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
  | Ok pair =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨source_words, candidate_words⟩ := pair
    apply bind_success_congr
    intro right
    cases right with
    | Err error =>
      simp! only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.IntoFrom.into,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
        NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
        bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
    | Ok right =>
      simp only [bind_tc_ok]
      apply bind_success_congr
      intro left
      cases left with
      | Err error =>
        simp! only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.IntoFrom.into,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
          periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
          NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError,
          NavierEndpointCallerSource.periodic.endpoint.EndpointAssessmentError.Insts.CoreConvertFromNumericalError.from,
          bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
      | Ok left =>
        simp only [bind_tc_ok]
        apply bind_success_congr
        intro source_slice
        apply bind_success_congr
        intro admitted
        cases admitted with
        | Err error => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and]
        | Ok admitted =>
          apply bind_success_congr
          intro candidate_slice
          apply bind_success_congr
          intro assessed
          obtain ⟨assessed, reachedRhs, reachedEndpoint⟩ := assessed
          cases assessed with
          | Ok output =>
            constructor <;> intro same
            all_goals
              obtain ⟨report_same, budgets_same⟩ := Prod.mk.inj (Result.ok.inj same)
              obtain ⟨rhs_same, endpoint_same⟩ := Prod.mk.inj budgets_same
              have output_same := core.result.Result.Ok.inj report_same
              subst output
              subst reachedRhs
              subst reachedEndpoint
              rfl
          | Err error => constructor <;> intro impossible <;> cases impossible

theorem duration_shared (word : Std.U64) :
    reference.duration.Duration.from_bits word =
      NavierArithmeticSource.reference.duration.Duration.from_bits word := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

/-- Successful staging exposes the actual time decode and assessment of its candidate. -/
theorem produced_assessment [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    ∃ word duration,
      NavierArithmeticSource.reference.duration.Duration.from_bits word = ok (.Ok duration) ∧
      staged.prepared.assessment.duration = duration ∧
      staged.prepared.assessment.limit = limit ∧
      NavierEndpointCallerSource.periodic.PeriodicTransport.assess_endpoint owner.physical.model
        (alloc.vec.Vec.deref owner.physical.state.dissolved)
        (alloc.vec.Vec.deref staged.prepared.prepared.candidate.dissolved)
        duration limit rhs endpoint = ok (.Ok staged.prepared.assessment, afterRhs, afterEndpoint) := by
  obtain ⟨stage⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨audit⟩ := audited_returned owner.physical target limit rhs afterRhs endpoint afterEndpoint
    staged.prepared stage.prepareBack stage.preparation_call
  obtain ⟨prepared_same, _, assessed⟩ := assessment_returned audit.prepared owner.physical.model
    audit.duration limit rhs afterRhs endpoint afterEndpoint staged.prepared audit.auditBack audit.assessment_call
  obtain ⟨_, _, _, old_state, _, _, _⟩ := preparation_returned owner.physical audit.interval audit.prepared
    audit.prepareBack audit.preparation_call
  have state_same : staged.prepared.prepared.state = owner.physical.state := by
    rw [prepared_same]; exact old_state
  have assessed' := (assessment_success_shared owner.physical.model _ _ audit.duration limit
    rhs afterRhs endpoint afterEndpoint staged.prepared.assessment).mp
      (by simpa only [← prepared_same, state_same] using assessed)
  obtain ⟨acquired⟩ := EndpointAcquisition.returned _ _ _ _ _ _ _ _ _ _ assessed'
  have arithmetic_called := acquired.called
  rw [EndpointCapture.assessment_shared] at arithmetic_called
  obtain ⟨report⟩ := OwnedEndpoint.returned _ _ _ _ _ _ _ _ _ arithmetic_called
  refine ⟨audit.interval.duration.bits, audit.duration, ?_, ?_, ?_, assessed'⟩
  · simpa only [duration_shared] using audit.duration_call
  · rw [report.report_eq]; rfl
  · rw [report.report_eq]; rfl

structure Evidence [NavierSource.PublicTypes] (owner : EpisodeDelayOwner) (staged : StagedEpisodeDelay)
    (limitWord : Std.U64) (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : EndpointBudget) where
  words : NavierArithmeticSource.reference.rhs.Words
  admitted : RhsAudit.InputAdmitted words
  matched : Navier.Endpoint.Operator.Matches owner.physical.model (RhsAudit.inputRing words admitted)
  source_bits : words.source = Adapter.words (alloc.vec.Vec.deref owner.physical.state.dissolved)
  right_bits : words.right_rate = owner.physical.model.right_rate.bits
  left_bits : words.left_rate = owner.physical.model.left_rate.bits
  source_length : owner.physical.state.dissolved.val.length = words.source.val.length
  candidate_length : staged.prepared.prepared.candidate.dissolved.val.length = words.source.val.length
  report_words : NavierArithmeticSource.reference.transport.periodic.audit.Audit.words
    staged.prepared.assessment.audit = ok words
  duration_origin : NavierArithmeticSource.reference.duration.Duration.from_bits
    staged.prepared.assessment.duration.bits = ok (.Ok staged.prepared.assessment.duration)
  duration_valid : Duration.Valid staged.prepared.assessment.duration
  limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
    limitWord = ok (.Ok staged.prepared.assessment.limit)
  limit_bits : staged.prepared.assessment.limit.bits = limitWord
  limit_valid : EndpointLimits.Valid staged.prepared.assessment.limit
  candidate_bits : NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport.impl.candidate
    staged.prepared.assessment = ok (Adapter.words (alloc.vec.Vec.deref staged.prepared.prepared.candidate.dissolved))
  rhs_paid : afterRhs.remaining.val + 2 = rhs.remaining.val
  endpoint_paid : afterEndpoint.remaining.val + 1 = endpoint.remaining.val
  error : Navier.Endpoint.distance (field (RhsAudit.inputRing words admitted) staged.prepared.prepared.candidate)
    ((RhsAudit.inputRing words admitted).endpoint (AffineTime.elapsed staged.prepared.assessment.duration)
      (field (RhsAudit.inputRing words admitted) owner.physical.state)) ≤ (OwnedEndpoint.radius staged.prepared.assessment : ℝ)
  within : staged.prepared.assessment.conclusion = .WithinLimit →
    (OwnedEndpoint.radius staged.prepared.assessment : ℝ) ≤ EndpointLimits.realLimit staged.prepared.assessment.limit

/-- The local endpoint bound, word custody and reached debits are source-derived. -/
theorem produced_endpoint_evidence [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limitWord : Std.U64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (limit_origin : NavierArithmeticSource.reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit.from_bits
      limitWord = ok (.Ok limit))
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    Nonempty (Evidence owner staged limitWord rhs afterRhs endpoint afterEndpoint) := by
  obtain ⟨word, duration, decoded, same_duration, same_limit, assessed⟩ :=
    produced_assessment owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨acquired⟩ := EndpointAcquisition.returned _ _ _ _ _ _ _ _ _ _ assessed
  obtain ⟨words, admitted, matched, source, right, left, observed, time, retained_limit,
    candidate, paid, endpoint_paid, error⟩ := EndpointAcquisition.bound_error _ _ _ word duration
      limitWord limit rhs afterRhs endpoint afterEndpoint staged.prepared.assessment
      (by simpa only [← EndpointCapture.duration_shared] using decoded) limit_origin assessed
  have duration_checked := Duration.from_bits_spec word
  simp only [decoded, WP.spec_ok] at duration_checked
  have limit_checked := EndpointLimits.from_bits_spec limitWord
  simp only [limit_origin, WP.spec_ok] at limit_checked
  have source_length : owner.physical.state.dissolved.val.length = words.source.val.length := by
    rw [source]
    simp only [Adapter.words, alloc.vec.Vec.deref, List.length_map]
  have candidate_length : staged.prepared.prepared.candidate.dissolved.val.length = words.source.val.length := by
    rw [← source_length]
    exact acquired.candidate_length.trans acquired.source_length.symm
  have arithmetic_called := acquired.called
  rw [EndpointCapture.assessment_shared] at arithmetic_called
  refine ⟨⟨words, admitted, matched, source, right, left, source_length, candidate_length,
    observed, ?_, ?_, ?_, retained_limit, ?_, candidate, paid, endpoint_paid, ?_, ?_⟩⟩
  · rw [same_duration, duration_checked.1]; exact decoded
  · rw [same_duration]; exact duration_checked.2
  · rw [same_limit]; exact limit_origin
  · rw [same_limit]; exact limit_checked.2
  · simpa only [field, RhsAudit.inputRing, source] using error
  · intro within
    exact OwnedEndpoint.radius_within acquired.model (Adapter.words (alloc.vec.Vec.deref
      staged.prepared.prepared.candidate.dissolved)) duration limitWord limit rhs afterRhs
      endpoint afterEndpoint staged.prepared.assessment limit_origin arithmetic_called within

/-- The stored next radius and time are exact sums of the inherited ledger and report. -/
theorem produced_history_update [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    PolygonMeaning.amountRadius staged.next.radius =
        PolygonMeaning.amountRadius owner.radius + OwnedEndpoint.radius staged.prepared.assessment ∧
      (denote staged.next.elapsed : ℝ) / 2 ^ 1074 =
        (denote owner.elapsed : ℝ) / 2 ^ 1074 + AffineTime.elapsed staged.prepared.assessment.duration := by
  obtain ⟨stage⟩ := stage_returned owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  obtain ⟨word, duration, decoded, same_duration, _, _⟩ :=
    produced_assessment owner target limit rhs afterRhs endpoint afterEndpoint staged back actual
  have valid := Duration.from_bits_spec word
  simp only [decoded, WP.spec_ok] at valid
  have radius := HistoryDelay.amount_after_delay_spec owner.radius staged.prepared.assessment.numerator
  have radius_bridge : reference.history.delay.AmountRadius.after_delay
      owner.radius staged.prepared.assessment.numerator =
        NavierArithmeticSource.reference.history.delay.AmountRadius.after_delay
          owner.radius staged.prepared.assessment.numerator := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  have radius_called : NavierArithmeticSource.reference.history.delay.AmountRadius.after_delay
      owner.radius staged.prepared.assessment.numerator = ok (.Ok staged.next.radius) := by
    rw [← radius_bridge]; exact stage.radius_call
  simp only [radius_called, WP.spec_ok] at radius
  have elapsed := HistoryDelay.elapsed_after_delay_spec owner.elapsed staged.prepared.assessment.duration
    (same_duration.symm ▸ valid.2)
  have elapsed_bridge : reference.history.delay.ElapsedTime.after_delay
      owner.elapsed staged.prepared.assessment.duration =
        NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
          owner.elapsed staged.prepared.assessment.duration := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  have elapsed_called : NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
      owner.elapsed staged.prepared.assessment.duration = ok (.Ok staged.next.elapsed) := by
    rw [← elapsed_bridge]; exact stage.elapsed_call
  simp only [elapsed_called, WP.spec_ok] at elapsed
  constructor
  · apply NNReal.eq
    change (denote staged.next.radius : ℝ) / 2 ^ 4297 =
      (denote owner.radius : ℝ) / 2 ^ 4297 + (denote staged.prepared.assessment.numerator : ℝ) / 2 ^ 4297
    rw [radius.1, Nat.cast_add, add_div]
  · simp only [elapsed.1, Nat.cast_add, add_div, AffineTime.elapsed]

end Navier.Verification.EpisodeEndpoint

/-- info: 'Navier.Verification.EpisodeEndpoint.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.field
/-- info: 'Navier.Verification.EpisodeEndpoint.assessment_success_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.assessment_success_shared
/-- info: 'Navier.Verification.EpisodeEndpoint.duration_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.duration_shared
/-- info: 'Navier.Verification.EpisodeEndpoint.produced_assessment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.produced_assessment
/-- info: 'Navier.Verification.EpisodeEndpoint.Evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.Evidence
/-- info: 'Navier.Verification.EpisodeEndpoint.produced_endpoint_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.produced_endpoint_evidence
/-- info: 'Navier.Verification.EpisodeEndpoint.produced_history_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.EpisodeEndpoint.produced_history_update
