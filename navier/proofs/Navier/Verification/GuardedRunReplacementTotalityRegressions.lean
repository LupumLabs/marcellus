import Navier.Verification.GuardedRunReplacementTotality

namespace Navier.Verification.GuardedRunReplacementTotalityRegressions

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView analysisAt)
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedRunReplacementTotality
open Navier.Verification.EpisodeProducer

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem successful_polygon_count (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (polygon updated : PolygonBudget) (bound : PolygonBound)
    (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
      model slabs inherited polygon = ok (.Ok bound, updated)) :
    1 ≤ slabs.val.length ∧ slabs.val.length ≤ 8 := by
  obtain ⟨history, same, shape, paid⟩ := PolygonConstruction.evaluate_success_shape
    model slabs inherited polygon updated bound
    (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon]
      using called)
  exact ⟨shape.nonempty, shape.bounded⟩

theorem successful_polygon_dimensions (view : IntervalSource) (input : InputCapture view)
    (model : reference.transport.periodic.Periodic) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (bound : PolygonBound)
    (operator : NavierArithmeticSource.reference.transport.periodic.Periodic.new
      input.source input.right input.left = ok (.Ok model))
    (called : NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon
      model slabs view.inherited polygon = ok (.Ok bound, updated)) :
    ∀ index, index < slabs.val.length →
      (analysisAt slabs index).endpoint.val.length = input.source.val.length := by
  have admitted := PeriodicAdmission.new_spec input.source input.right input.left
    input.source_valid input.right_valid input.left_valid
  simp only [operator, spec_ok] at admitted
  obtain ⟨source_same, right_same, left_same, valid⟩ := admitted
  obtain ⟨history, same, shape, paid⟩ := PolygonConstruction.evaluate_success_shape
    model slabs view.inherited polygon updated bound
    (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon]
      using called)
  intro index inside
  have dimensions := (shape.shape index (Nat.zero_le index) inside).1
  change (analysisAt slabs index).endpoint.val.length = model.source.val.length at dimensions
  simpa only [source_same] using dimensions

section Checker

variable (view : IntervalSource) (slabs : Slice PolygonSlab)
variable (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
variable (input : InputCapture view) (duration : Duration.Valid view.assessment.duration)
include input duration

theorem actual_zero_polygon (slabs_valid : SlabsValid slabs) (empty : polygon.remaining = 0#usize) :
    ∃ returned,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (returned, polygon, capture) ∧
      ((∃ error, returned = .Err (.Operator error)) ∨ returned = .Err (.Polygon .Exhausted)) := by
  obtain ⟨returned, updated, final, actual, trace⟩ :=
    check_owned_analysis_total view slabs polygon capture input duration slabs_valid
  have accounting := trace_polygon_accounting view slabs polygon updated capture final returned trace
  cases trace with
  | operator input error called => exact ⟨_, actual, Or.inl ⟨error, rfl⟩⟩
  | polygon input model error updated operator called =>
    simp only [PolygonAccounting, if_pos empty, core.result.Result.Err.injEq,
      GuardedAnalysisError.Polygon.injEq] at accounting
    rcases accounting with ⟨same_error, same_budget⟩
    subst updated
    exact ⟨_, by simpa only [same_error] using actual, Or.inr rfl⟩
  | history => simp only [PolygonAccounting, if_pos empty, core.result.Result.Err.injEq,
      reduceCtorEq, false_and] at accounting
  | mismatch => simp only [PolygonAccounting, if_pos empty, core.result.Result.Err.injEq,
      reduceCtorEq, false_and] at accounting
  | capture => simp only [PolygonAccounting, if_pos empty, core.result.Result.Err.injEq,
      reduceCtorEq, false_and] at accounting
  | success => simp only [PolygonAccounting, if_pos empty, reduceCtorEq, false_and] at accounting

theorem actual_zero_capture (slabs_valid : SlabsValid slabs) (empty : capture.remaining = 0#usize) :
    ∃ error updated,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (.Err error, updated, capture) := by
  obtain ⟨returned, updated, final, actual, trace⟩ :=
    check_owned_analysis_total view slabs polygon capture input duration slabs_valid
  cases trace with
  | operator input error called => exact ⟨_, _, actual⟩
  | polygon input model error updated operator called => exact ⟨_, _, actual⟩
  | history input model bound updated error operator polygon_call called => exact ⟨_, _, actual⟩
  | mismatch input model bound updated expected elapsed operator polygon_call history elapsed_call compared =>
    exact ⟨_, _, actual⟩
  | capture input model bound updated expected elapsed error final operator polygon_call history elapsed_call compared called =>
    have exhausted := OwnedPolygon.capture_exhausted bound capture empty
    have same_budget : final = capture := congrArg Prod.snd (Result.ok.inj (called.symm.trans exhausted))
    subst final
    exact ⟨_, _, actual⟩
  | success input model bound updated expected elapsed owned final operator polygon_call history elapsed_call compared called =>
    rw [OwnedPolygon.capture_exhausted bound capture empty] at called
    cases called

theorem actual_empty_slabs (empty : slabs.val = []) :
    ∃ returned updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (returned, updated, final) ∧
      CheckTrace view slabs polygon capture returned updated final := by
  have coherent : SlabsValid slabs := by
    intro index inside
    simp only [empty, List.length_nil, Nat.not_lt_zero] at inside
  exact check_owned_analysis_total view slabs polygon capture input duration coherent

theorem actual_bad_count (slabs_valid : SlabsValid slabs)
    (bad : slabs.val.length = 0 ∨ 8 < slabs.val.length) :
    ∃ error updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (.Err error, updated, final) := by
  obtain ⟨returned, updated, final, actual, trace⟩ :=
    check_owned_analysis_total view slabs polygon capture input duration slabs_valid
  cases trace with
  | operator input error called => exact ⟨_, _, _, actual⟩
  | polygon input model error updated operator called => exact ⟨_, _, _, actual⟩
  | history input model bound updated error operator polygon_call called =>
    have shape := successful_polygon_count _ _ _ _ _ _ polygon_call
    rcases bad with zero | too_many <;> omega
  | mismatch input model bound updated expected elapsed operator polygon_call history elapsed_call compared =>
    have shape := successful_polygon_count _ _ _ _ _ _ polygon_call
    rcases bad with zero | too_many <;> omega
  | capture input model bound updated expected elapsed error final operator polygon_call history elapsed_call compared called =>
    have shape := successful_polygon_count _ _ _ _ _ _ polygon_call
    rcases bad with zero | too_many <;> omega
  | success input model bound updated expected elapsed owned final operator polygon_call history elapsed_call compared called =>
    have shape := successful_polygon_count _ _ _ _ _ _ polygon_call
    rcases bad with zero | too_many <;> omega

theorem actual_bad_dimensions (slabs_valid : SlabsValid slabs) (index : Nat)
    (inside : index < slabs.val.length)
    (bad : (analysisAt slabs index).endpoint.val.length ≠ input.source.val.length) :
    ∃ error updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (.Err error, updated, final) := by
  have lengths (captured : InputCapture view) : captured.source.val.length = input.source.val.length := by
    rw [captured.source_length, captured.words_length, ← input.words_length, ← input.source_length]
  obtain ⟨returned, updated, final, actual, trace⟩ :=
    check_owned_analysis_total view slabs polygon capture input duration slabs_valid
  cases trace with
  | operator input error called => exact ⟨_, _, _, actual⟩
  | polygon input model error updated operator called => exact ⟨_, _, _, actual⟩
  | history captured model bound updated error operator polygon_call called =>
    exact False.elim (bad ((successful_polygon_dimensions view captured model slabs polygon updated bound
      operator polygon_call index inside).trans (lengths captured)))
  | mismatch captured model bound updated expected elapsed operator polygon_call history elapsed_call compared =>
    exact False.elim (bad ((successful_polygon_dimensions view captured model slabs polygon updated bound
      operator polygon_call index inside).trans (lengths captured)))
  | capture captured model bound updated expected elapsed error final operator polygon_call history elapsed_call compared called =>
    exact False.elim (bad ((successful_polygon_dimensions view captured model slabs polygon updated bound
      operator polygon_call index inside).trans (lengths captured)))
  | success captured model bound updated expected elapsed owned final operator polygon_call history elapsed_call compared called =>
    exact False.elim (bad ((successful_polygon_dimensions view captured model slabs polygon updated bound
      operator polygon_call index inside).trans (lengths captured)))

end Checker

section Pending

variable (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
variable (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
variable (input : InputCapture (stagedView pending.staged pending.manifest))
variable (duration : Duration.Valid pending.staged.prepared.assessment.duration) (slabs_valid : SlabsValid slabs)
include input duration slabs_valid

theorem actual_refusal_custody :
    ∃ returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      ∀ refusal, returned = .Err refusal →
        refusal.pending = pending ∧ back (.Err refusal) = pending ∧
        back = replacementBackward pending (.Err refusal) ∧
        IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
          slabs polygon capture = ok (.Err refusal.error, updated, final) := by
  obtain ⟨checked, returned, back, updated, final, actual, helper, trace, shape, backward, restored⟩ :=
    replace_analysis_total pending slabs polygon capture input duration slabs_valid
  refine ⟨returned, back, updated, final, actual, ?_⟩
  intro refusal refused
  subst returned
  exact replace_refusal_custody pending slabs polygon updated capture final refusal back actual

theorem actual_success_custody :
    ∃ returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      ∀ replaced, returned = .Ok replaced →
        ∃ analysis : OwnedPolygonBound,
          IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
            slabs polygon capture = ok (.Ok analysis, updated, final) ∧
          replaced = { pending with phase := .Checked analysis (.Unpaid 0#usize) } ∧
          back = replacementBackward pending (.Ok replaced) ∧ back (.Ok replaced) = pending := by
  obtain ⟨checked, returned, back, updated, final, actual, helper, trace, shape, backward, restored⟩ :=
    replace_analysis_total pending slabs polygon capture input duration slabs_valid
  refine ⟨returned, back, updated, final, actual, ?_⟩
  intro replaced succeeded
  subst returned
  exact replace_success_custody pending slabs polygon updated capture final replaced back actual

end Pending

theorem actual_producer_continuation [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (pending : PendingGuardedDelay) (stageBack : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok pending.staged, stageBack, afterRhs, afterEndpoint))
    (slabs : Slice PolygonSlab) (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
    (slabs_valid : SlabsValid slabs) :
    ∃ returned back updated final,
      PendingGuardedDelay.replace_analysis pending slabs polygon capture = ok (returned, back, updated, final) ∧
      back returned = pending := by
  obtain ⟨checked, returned, back, updated, final, called, helper, trace, shape, backward, restored⟩ :=
    produced_replace_analysis_total owner target limit rhs afterRhs endpoint afterEndpoint pending stageBack
      actual slabs polygon capture slabs_valid
  exact ⟨returned, back, updated, final, called, restored⟩

end Navier.Verification.GuardedRunReplacementTotalityRegressions

/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.successful_polygon_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.successful_polygon_count
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.successful_polygon_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.successful_polygon_dimensions
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_zero_polygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_zero_polygon
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_zero_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_zero_capture
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_empty_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_empty_slabs
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_count
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_dimensions
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_refusal_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_refusal_custody
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_success_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_success_custody
/-- info: 'Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_producer_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_producer_continuation
