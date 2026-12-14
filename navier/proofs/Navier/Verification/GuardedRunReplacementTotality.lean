import Navier.Verification.GuardedRunInputs

/-! Normal totality of the actual owned-analysis checker and replacement. -/
namespace Navier.Verification.GuardedRunReplacementTotality

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView analysisAt)
open Navier.Verification.GuardedContinuation
open Navier.Verification.OwnedAnalysis
open Navier.Verification.OwnedPolygonBridge
open Navier.Verification.EpisodeProducer

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

/-- Typed values only; count, dimensions and positive duration remain fallible checks. -/
def SlabsValid (slabs : Slice PolygonSlab) : Prop :=
  ∀ index, index < slabs.val.length →
    PeriodicReference.ValidValues (analysisAt slabs index).endpoint.val ∧
      Duration.Valid (analysisAt slabs index).duration

abbrev Checked := core.result.Result OwnedPolygonBound GuardedAnalysisError

theorem elapsed_history_agrees (duration : reference.duration.Duration) :
    reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO duration =
      NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
        NavierArithmeticSource.reference.history.ElapsedTime.ZERO duration := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

/-- Successful polygon construction supplies the lower and upper index bounds. -/
theorem elapsed_total (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound) :
    ∃ elapsed, PolygonBound.elapsed bound = ok elapsed := by
  obtain ⟨last, subtracted, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len bound.slabs) (y := 1#usize)
      (by have lower := admitted.nonempty; scalar_tac))
  have last_value : last.val = bound.slabs.val.length - 1 := by scalar_tac
  obtain ⟨elapsed, read, same⟩ := spec_imp_exists
    (Array.index_usize_spec bound.cuts last (by have upper := admitted.slabs; scalar_tac))
  refine ⟨elapsed, ?_⟩
  simp only [PolygonBound.elapsed, subtracted, read, bind_tc_ok]

/-- Ordered actual subcalls, including normal refusals and both reached budgets. -/
inductive CheckTrace (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) :
    Checked → PolygonBudget → PolygonCaptureBudget → Prop
  | operator (input : InputCapture view) (error : reference.transport.periodic.InputError)
      (called : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Err error)) :
      CheckTrace view slabs polygon capture (.Err (.Operator error)) polygon capture
  | polygon (input : InputCapture view) (model : reference.transport.periodic.Periodic)
      (error : PolygonError) (updated : PolygonBudget)
      (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Ok model))
      (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
        model slabs view.inherited polygon = ok (.Err error, updated)) :
      CheckTrace view slabs polygon capture (.Err (.Polygon error)) updated capture
  | history (input : InputCapture view) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (error : reference.history.HistoryError)
      (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Ok model))
      (polygon_call : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
        model slabs view.inherited polygon = ok (.Ok bound, updated))
      (called : NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
        NavierArithmeticSource.reference.history.ElapsedTime.ZERO view.assessment.duration = ok (.Err error)) :
      CheckTrace view slabs polygon capture (.Err (.DurationHistory error)) updated capture
  | mismatch (input : InputCapture view) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Ok model))
      (polygon_call : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
        model slabs view.inherited polygon = ok (.Ok bound, updated))
      (history : NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
        NavierArithmeticSource.reference.history.ElapsedTime.ZERO view.assessment.duration = ok (.Ok expected))
      (elapsed_call : PolygonBound.elapsed bound = ok elapsed)
      (compared : NavierArithmeticSource.hybrid.reference_episode.guarded.same_elapsed elapsed expected = ok false) :
      CheckTrace view slabs polygon capture (.Err (.DurationMismatch view.assessment.duration.bits)) updated capture
  | capture (input : InputCapture view) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (error : PolygonCaptureError) (final : PolygonCaptureBudget)
      (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Ok model))
      (polygon_call : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
        model slabs view.inherited polygon = ok (.Ok bound, updated))
      (history : NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
        NavierArithmeticSource.reference.history.ElapsedTime.ZERO view.assessment.duration = ok (.Ok expected))
      (elapsed_call : PolygonBound.elapsed bound = ok elapsed)
      (compared : NavierArithmeticSource.hybrid.reference_episode.guarded.same_elapsed elapsed expected = ok true)
      (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.capture
        bound capture = ok (.Err error, final)) :
      CheckTrace view slabs polygon capture (.Err (.Capture error)) updated final
  | success (input : InputCapture view) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (owned : OwnedPolygonBound) (final : PolygonCaptureBudget)
      (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
        input.source input.right input.left = ok (.Ok model))
      (polygon_call : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
        model slabs view.inherited polygon = ok (.Ok bound, updated))
      (history : NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
        NavierArithmeticSource.reference.history.ElapsedTime.ZERO view.assessment.duration = ok (.Ok expected))
      (elapsed_call : PolygonBound.elapsed bound = ok elapsed)
      (compared : NavierArithmeticSource.hybrid.reference_episode.guarded.same_elapsed elapsed expected = ok true)
      (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.capture
        bound capture = ok (.Ok owned, final)) :
      CheckTrace view slabs polygon capture (.Ok owned) updated final

theorem trace_called (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget) (returned : Checked)
    (trace : CheckTrace view slabs polygon capture returned updated final) :
    IntervalSource.check_owned_analysis view slabs polygon capture = ok (returned, updated, final) := by
  cases trace with
  | operator input error called =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, called, bind_tc_ok]
  | polygon input model error updated operator called =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, operator,
      polygon_agrees, called, bind_tc_ok]
  | history input model bound updated error operator polygon_call called =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, operator,
      polygon_agrees, polygon_call,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      elapsed_history_agrees, called, bind_tc_ok]
  | mismatch input model bound updated expected elapsed operator polygon_call history elapsed_call compared =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, operator,
      polygon_agrees, polygon_call,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      elapsed_history_agrees, history, elapsed_call, comparison_agrees, compared,
      reference.duration.Duration.to_bits, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | capture input model bound updated expected elapsed error final operator polygon_call history elapsed_call compared called =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, operator,
      polygon_agrees, polygon_call,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      elapsed_history_agrees, history, elapsed_call, comparison_agrees, compared,
      capture_agrees, called, bind_tc_ok, ↓reduceIte]
  | success input model bound updated expected elapsed owned final operator polygon_call history elapsed_call compared called =>
    simp! only [IntervalSource.check_owned_analysis,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      words_agrees, source_copy_agrees, zero_operand_agrees, decode_agrees,
      input.words_called, input.source_called, input.right_called, input.left_called,
      core.option.Option.unwrap, ofOption, input.sliced, operator_agrees, operator,
      polygon_agrees, polygon_call,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
      elapsed_history_agrees, history, elapsed_call, comparison_agrees, compared,
      capture_agrees, called, bind_tc_ok, ↓reduceIte]

/-- No target-call success, structural admission or positive-budget premise. -/
theorem check_owned_analysis_total (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget) (input : InputCapture view)
    (duration : Duration.Valid view.assessment.duration) (slabs_valid : SlabsValid slabs) :
    ∃ returned updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (returned, updated, final) ∧
      CheckTrace view slabs polygon capture returned updated final := by
  obtain ⟨operator_result, operator_call, operator_meaning⟩ := spec_imp_exists
    (PeriodicAdmission.new_spec input.source input.right input.left
      input.source_valid input.right_valid input.left_valid)
  cases operator_result with
  | Err error =>
    have trace := CheckTrace.operator (slabs := slabs) (polygon := polygon) (capture := capture)
      input error operator_call
    exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩
  | Ok model =>
    obtain ⟨source_same, right_same, left_same, valid_model⟩ := operator_meaning
    have coherent : PolygonConstruction.CoherentSlabs
        (PolygonConstructionAdmission.originalInput model slabs view.inherited) := slabs_valid
    obtain ⟨polygon_result, polygon_call, polygon_meaning⟩ := spec_imp_exists
      (PolygonConstruction.public_polygon_spec model slabs view.inherited polygon valid_model coherent)
    rcases polygon_result with ⟨polygon_result, updated⟩
    cases polygon_result with
    | Err error =>
      have trace := CheckTrace.polygon (capture := capture) input model error updated operator_call polygon_call
      exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩
    | Ok bound =>
      have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs view.inherited
        polygon updated bound valid_model.maximum polygon_call
      obtain ⟨history_result, history_call, history_meaning⟩ := spec_imp_exists
        (HistoryDelay.elapsed_after_delay_spec NavierArithmeticSource.reference.history.ElapsedTime.ZERO
          view.assessment.duration duration)
      cases history_result with
      | Err error =>
        have trace := CheckTrace.history (capture := capture) input model bound updated error
          operator_call polygon_call history_call
        exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩
      | Ok expected =>
        obtain ⟨elapsed, elapsed_call⟩ := elapsed_total bound bound_admitted
        obtain ⟨comparison, frames, compared, comparison_trace, bounded_frames, equal⟩ :=
          GuardedIntervalCapture.same_elapsed_spec elapsed expected
        cases comparison with
        | false =>
          have trace := CheckTrace.mismatch (capture := capture) input model bound updated expected elapsed
            operator_call polygon_call history_call elapsed_call compared
          exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩
        | true =>
          by_cases empty : capture.remaining = 0#usize
          · have copied := OwnedPolygon.capture_exhausted bound capture empty
            have trace := CheckTrace.capture input model bound updated expected elapsed .Exhausted capture
              operator_call polygon_call history_call elapsed_call compared copied
            exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩
          · obtain ⟨owned, final, copied, same, debit⟩ :=
              OwnedPolygon.capture_positive bound bound_admitted capture (by scalar_tac)
            have trace := CheckTrace.success input model bound updated expected elapsed owned final
              operator_call polygon_call history_call elapsed_call compared copied
            exact ⟨_, _, _, trace_called _ _ _ _ _ _ _ trace, trace⟩

theorem successful_polygon_paid (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (polygon updated : PolygonBudget) (bound : PolygonBound)
    (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
      model slabs inherited polygon = ok (.Ok bound, updated)) :
    polygon.remaining ≠ 0#usize ∧ PolygonConstructionAdmission.Paid polygon updated := by
  have paid := PolygonConstruction.retained_debit model slabs inherited polygon updated (.Ok bound)
    (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon] using called)
  by_cases empty : polygon.remaining = 0#usize
  · simp only [if_pos empty, reduceCtorEq, false_and] at paid
  · exact ⟨empty, by simpa only [if_neg empty] using paid⟩

def PolygonAccounting (polygon updated : PolygonBudget) (returned : Checked) : Prop :=
  match returned with
  | .Err (.Operator _) => updated = polygon
  | _ => if polygon.remaining = 0#usize then
      returned = .Err (.Polygon .Exhausted) ∧ updated = polygon
    else PolygonConstructionAdmission.Paid polygon updated

theorem trace_polygon_accounting (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget) (returned : Checked)
    (trace : CheckTrace view slabs polygon capture returned updated final) :
    PolygonAccounting polygon updated returned := by
  cases trace with
  | operator => rfl
  | polygon input model error updated operator called =>
    have paid := PolygonConstruction.retained_debit model slabs view.inherited polygon updated (.Err error)
      (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon] using called)
    by_cases empty : polygon.remaining = 0#usize
    · simp only [if_pos empty, core.result.Result.Err.injEq] at paid
      simp only [PolygonAccounting, if_pos empty]
      exact ⟨by rw [paid.1], paid.2⟩
    · simpa only [PolygonAccounting, if_neg empty] using paid
  | history input model bound updated error operator polygon_call called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon_call
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | mismatch input model bound updated expected elapsed operator polygon_call history elapsed_call compared =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon_call
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | capture input model bound updated expected elapsed error final operator polygon_call history elapsed_call compared called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon_call
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | success input model bound updated expected elapsed owned final operator polygon_call history elapsed_call compared called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon_call
    simpa only [PolygonAccounting, if_neg nonempty] using paid

/-- The actual consuming method lifts each helper result without another fallible call. -/
theorem replace_call_from_check (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget) (checked : Checked)
    (called : IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
      slabs polygon capture = ok (checked, updated, final)) :
    ∃ returned back, PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (returned, back, updated, final) := by
  have source_called : IntervalSource.capture pending.staged pending.manifest =
      ok (stagedView pending.staged pending.manifest) := rfl
  cases checked <;>
    simp only [PendingGuardedDelay.replace_analysis, source_called, called, bind_tc_ok] <;>
    exact ⟨_, _, rfl⟩

theorem replace_analysis_total (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (input : InputCapture (stagedView pending.staged pending.manifest))
    (duration : Duration.Valid pending.staged.prepared.assessment.duration) (slabs_valid : SlabsValid slabs) :
    ∃ checked returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (checked, updated, final) ∧
      CheckTrace (stagedView pending.staged pending.manifest) slabs polygon capture checked updated final ∧
      (match checked with
        | .Ok analysis => returned = .Ok { pending with phase := .Checked analysis (.Unpaid 0#usize) }
        | .Err error => returned = .Err ⟨pending, error⟩) ∧
      back = replacementBackward pending returned ∧ back returned = pending := by
  obtain ⟨checked, updated, final, checked_call, trace⟩ := check_owned_analysis_total
    (stagedView pending.staged pending.manifest) slabs polygon capture input duration slabs_valid
  obtain ⟨returned, back, actual⟩ := replace_call_from_check pending slabs polygon updated capture final checked checked_call
  obtain ⟨observed, observed_call, shape, backward⟩ := replace_analysis_returned
    pending slabs polygon updated capture final returned back actual
  have identical : (observed, updated, final) = (checked, updated, final) :=
    Result.ok.inj (observed_call.symm.trans checked_call)
  have checked_same : observed = checked := congrArg Prod.fst identical
  subst observed
  have restored : back returned = pending := by
    cases returned with
    | Err refusal => exact (replace_refusal_custody pending slabs polygon updated capture final refusal back actual).2.1
    | Ok replaced =>
      obtain ⟨analysis, called, same, backwards, restored⟩ :=
        replace_success_custody pending slabs polygon updated capture final replaced back actual
      exact restored
  exact ⟨checked, returned, back, updated, final, actual, checked_call, trace, shape, backward, restored⟩

theorem produced_check_owned_analysis_total [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (stageBack : StageReturned → EpisodeDelayOwner) (manifest : Manifest)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint = ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (slabs : Slice PolygonSlab) (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (slabs_valid : SlabsValid slabs) :
    ∃ returned updated final,
      IntervalSource.check_owned_analysis (stagedView staged manifest) slabs polygon capture = ok (returned, updated, final) ∧
      CheckTrace (stagedView staged manifest) slabs polygon capture returned updated final := by
  obtain ⟨input⟩ := Navier.Verification.GuardedRunInputs.produced_input_capture owner target limit rhs afterRhs
    endpoint afterEndpoint staged stageBack manifest actual
  have duration := Navier.Verification.GuardedRunInputs.produced_duration_valid owner target limit rhs afterRhs
    endpoint afterEndpoint staged stageBack actual
  exact check_owned_analysis_total _ slabs polygon capture input duration slabs_valid

theorem produced_replace_analysis_total [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PendingGuardedDelay) (stageBack : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok pending.staged, stageBack, afterRhs, afterEndpoint))
    (slabs : Slice PolygonSlab) (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (slabs_valid : SlabsValid slabs) :
    ∃ checked returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (checked, updated, final) ∧
      CheckTrace (stagedView pending.staged pending.manifest) slabs polygon capture checked updated final ∧
      (match checked with
        | .Ok analysis => returned = .Ok { pending with phase := .Checked analysis (.Unpaid 0#usize) }
        | .Err error => returned = .Err ⟨pending, error⟩) ∧
      back = replacementBackward pending returned ∧ back returned = pending := by
  obtain ⟨input⟩ := Navier.Verification.GuardedRunInputs.produced_input_capture owner target limit rhs afterRhs
    endpoint afterEndpoint pending.staged stageBack pending.manifest actual
  have duration := Navier.Verification.GuardedRunInputs.produced_duration_valid owner target limit rhs afterRhs
    endpoint afterEndpoint pending.staged stageBack actual
  exact replace_analysis_total pending slabs polygon capture input duration slabs_valid

end Navier.Verification.GuardedRunReplacementTotality

/-- info: 'Navier.Verification.GuardedRunReplacementTotality.elapsed_history_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.elapsed_history_agrees
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.elapsed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.elapsed_total
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.trace_called
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.check_owned_analysis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.check_owned_analysis_total
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.successful_polygon_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.successful_polygon_paid
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.trace_polygon_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.trace_polygon_accounting
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.replace_call_from_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.replace_call_from_check
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.replace_analysis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.replace_analysis_total
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.produced_check_owned_analysis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.produced_check_owned_analysis_total
/-- info: 'Navier.Verification.GuardedRunReplacementTotality.produced_replace_analysis_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotality.produced_replace_analysis_total
