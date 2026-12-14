import Navier.Verification.EpisodeProducer
import Navier.Verification.GuardedContinuation
import Navier.Verification.OwnedPolygonBridge

/-! Factory-derived association of the owned analysis with its actual staged source.
Normal-return inversion derives structural admission and copy fidelity. A Ready
call still needs its factory-derived paid manifest prefix for complete numerical
evidence; these results do not certify fabricated erased checkpoints or native
effects, exclusivity and Drop.
-/

namespace Navier.Verification.OwnedAnalysis

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedInterval (InputCapture stagedView)
open Navier.Verification.GuardedContinuation
open Navier.Verification.OwnedPolygonBridge

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

theorem operator_agrees (source : Slice FiniteBinary64) (right left : FiniteBinary64) :
    reference.transport.periodic.Periodic.new source right left =
      NavierArithmeticSource.reference.transport.periodic.Periodic.new source right left := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem decode_agrees (word : Std.U64) :
    FiniteBinary64.from_bits word =
      NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits word := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem words_agrees (audit : reference.transport.periodic.audit.Audit) :
    reference.transport.periodic.audit.Audit.words audit =
      NavierArithmeticSource.reference.transport.periodic.audit.Audit.words audit := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem source_copy_agrees (words : Slice Std.U64) (cell : Std.Usize)
    (source : Array FiniteBinary64 64#usize) :
    capture_source_from words cell source =
      NavierArithmeticSource.hybrid.reference_episode.guarded.capture_source_from words cell source := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem zero_operand_agrees : FiniteBinary64.ZERO =
    NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem endpoint_copy_agrees (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint : Array Std.U64 64#usize) :
    capture_endpoint_from nodes cell endpoint =
      NavierArithmeticSource.hybrid.reference_episode.guarded.capture_endpoint_from nodes cell endpoint := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem snapshot_agrees (source : EpisodeSnapshot) :
    capture_snapshot source = NavierArithmeticSource.hybrid.reference_episode.guarded.capture_snapshot source := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem comparison_agrees (elapsed expected : reference.history.ElapsedTime) :
    same_elapsed elapsed expected =
      NavierArithmeticSource.hybrid.reference_episode.guarded.same_elapsed elapsed expected := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

private theorem range_returned {α : Type} {width : Std.Usize} (array : Array α width)
    (count : Std.Usize) (slice : Slice α)
    (actual : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) array ⟨count⟩ = ok slice) :
    count.val ≤ width.val ∧ slice.val = array.val.take count.val ∧ slice.val.length = count.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at actual
  have bounded : count ≤ array.to_slice.length := by
    by_contra outside
    simp! only [core.slice.index.SliceIndexRangeToUsizeSlice.index, if_neg outside] at actual
    cases actual
  obtain ⟨returned, called, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨count⟩ array.to_slice bounded)
  have same : returned = slice := by simpa only [Result.ok.injEq] using called.symm.trans actual
  subst returned
  refine ⟨by simpa only [Array.to_slice, Slice.length, array.property] using bounded, ?_, ?_⟩
  · simpa only [Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] using values
  · simpa only [Slice.length] using length

theorem audit_words_returned (audit : reference.transport.periodic.audit.Audit)
    (words : reference.rhs.Words)
    (actual : reference.transport.periodic.audit.Audit.words audit = ok words) :
    audit.cells.val ≤ 64 ∧ words.source.val = audit.source.val.take audit.cells.val ∧
    words.source.val.length = audit.cells.val ∧ words.right_rate = audit.right_rate ∧
    words.left_rate = audit.left_rate := by
  unfold reference.transport.periodic.audit.Audit.words at actual
  obtain ⟨source, source_call, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨derivative, derivative_call, actual⟩ := bind_returned _ _ _ actual
  simp! only [Result.ok.injEq] at actual
  subst words
  obtain ⟨bounded, values, length⟩ := range_returned audit.source audit.cells source source_call
  exact ⟨bounded, values, length, rfl, rfl⟩

/-- Successful execution supplies a decoded trace; finite-word premises are not assumed. -/
theorem source_copy_returned_trace (words : Slice Std.U64) (cell : Std.Usize)
    (source final : Array FiniteBinary64 64#usize) (bounded : words.val.length ≤ 64)
    (actual : NavierArithmeticSource.hybrid.reference_episode.guarded.capture_source_from
      words cell source = ok final) :
    ∃ frames, GuardedIntervalCapture.SourceTrace words cell source final frames := by
  generalize remaining_eq : words.val.length - cell.val = remaining
  induction remaining using Nat.strong_induction_on generalizing cell source final with
  | h remaining ih =>
    rw [NavierArithmeticSource.hybrid.reference_episode.guarded.capture_source_from.eq_def] at actual
    by_cases finished : cell ≥ Slice.len words
    · simp only [if_pos finished, Result.ok.injEq] at actual
      subst final
      exact ⟨1, .terminal cell source finished⟩
    have inside : cell.val < words.val.length := by scalar_tac
    have slot : cell.val < 64 := by omega
    obtain ⟨word, read, at_word⟩ := spec_imp_exists (Slice.index_usize_spec words cell inside)
    have original : word = GuardedIntervalCapture.wordAt words cell.val := by
      simpa only [GuardedIntervalCapture.wordAt, List.getElem?_eq_getElem inside, Option.getD_some]
        using at_word
    simp only [if_neg finished, read, bind_tc_ok] at actual
    obtain ⟨decoded, decode_call, actual⟩ := bind_returned _ _ _ actual
    cases decoded with
    | none => simp only [core.option.Option.unwrap, ofOption] at actual; cases actual
    | some operand =>
      simp only [core.option.Option.unwrap, ofOption, bind_tc_ok] at actual
      obtain ⟨updated, update_call, update_eq⟩ := spec_imp_exists
        (Array.update_spec source cell operand (by scalar_tac))
      subst updated
      obtain ⟨next, added, advanced⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = cell.val + 1 := by scalar_tac
      rw [update_call, added, bind_tc_ok] at actual
      obtain ⟨frames, rest⟩ := ih (words.val.length - next.val) (by omega)
        next (source.set cell operand) final actual rfl
      exact ⟨frames + 1, .next cell next source final operand frames inside slot
        (by simpa only [original] using decode_call) added next_value rest⟩

/-- The actual input calls recover the assessed source words, decoded rates and safe slice. -/
theorem input_capture_returned (view : IntervalSource) (words : reference.rhs.Words)
    (buffer : Array FiniteBinary64 64#usize) (right left : FiniteBinary64) (source : Slice FiniteBinary64)
    (words_call : reference.transport.periodic.audit.Audit.words view.assessment.audit = ok words)
    (source_call : capture_source_from words.source 0#usize
      (Array.repeat 64#usize FiniteBinary64.ZERO) = ok buffer)
    (right_call : FiniteBinary64.from_bits words.right_rate = ok (some right))
    (left_call : FiniteBinary64.from_bits words.left_rate = ok (some left))
    (slice_call : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64)) buffer ⟨Slice.len words.source⟩ = ok source) :
    ∃ capture : InputCapture view,
      capture.words = words ∧ capture.buffer = buffer ∧ capture.right = right ∧
      capture.left = left ∧ capture.source = source := by
  obtain ⟨bounded, word_values, word_length, right_bits, left_bits⟩ :=
    audit_words_returned view.assessment.audit words words_call
  have copied_call := source_call
  rw [source_copy_agrees, zero_operand_agrees] at copied_call
  obtain ⟨frames, trace⟩ := source_copy_returned_trace words.source 0#usize _ buffer (by omega) copied_call
  have copied := GuardedIntervalCapture.source_trace_copied _ _ _ _ _ trace
  obtain ⟨slice_bound, values, length⟩ := range_returned buffer (Slice.len words.source) source slice_call
  have source_values : source.val = buffer.val.take words.source.val.length := by
    simpa only [Slice.len_val, Slice.length] using values
  have source_length : source.val.length = words.source.val.length := by
    simpa only [Slice.len_val, Slice.length] using length
  have decoded_right := FiniteOperand.from_bits_spec words.right_rate
  have decoded_left := FiniteOperand.from_bits_spec words.left_rate
  rw [decode_agrees] at right_call left_call
  simp only [right_call, spec_ok] at decoded_right
  simp only [left_call, spec_ok] at decoded_left
  have source_valid : PeriodicReference.ValidValues source.val := by
    intro index inside
    have active : index < words.source.val.length := by omega
    have same : source.val[index] = GuardedIntervalCapture.sourceAt buffer index := by
      have in_buffer : index < buffer.val.length := by rw [buffer.property]; omega
      simp only [source_values, GuardedIntervalCapture.sourceAt, GuardedIntervalCapture.arrayAt,
        List.getElem?_eq_getElem in_buffer, Option.getD_some, List.getElem_take]
    rw [same]
    exact (copied.decoded index (by scalar_tac) active).2.2
  rw [words_agrees] at words_call
  refine ⟨⟨words, buffer, right, left, source, words_call, word_values, word_length,
    right_bits, left_bits, copied_call, copied, right_call, left_call, slice_call,
    source_values, source_length, source_valid, decoded_right.2, decoded_left.2,
    decoded_right.1, decoded_left.1⟩, rfl, rfl, rfl, rfl, rfl⟩

private theorem compared_equal (elapsed expected : reference.history.ElapsedTime)
    (actual : same_elapsed elapsed expected = ok true) : elapsed = expected := by
  rw [comparison_agrees] at actual
  obtain ⟨returned, frames, called, trace, bounded, equivalent⟩ :=
    GuardedIntervalCapture.same_elapsed_spec elapsed expected
  have same : returned = true := by simpa only [Result.ok.injEq] using called.symm.trans actual
  exact equivalent.mp same

/-- Every field is attached to the one actual successful owned-analysis execution. -/
structure AnalysisExecution (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound) where
  input : InputCapture view
  model : reference.transport.periodic.Periodic
  bound : PolygonBound
  expected : reference.history.ElapsedTime
  elapsed : reference.history.ElapsedTime
  operator : reference.transport.periodic.Periodic.new input.source input.right input.left = ok (.Ok model)
  polygon_call : Periodic.polygon model slabs view.inherited polygon = ok (.Ok bound, afterPolygon)
  history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO
    view.assessment.duration = ok (.Ok expected)
  elapsed_called : PolygonBound.elapsed bound = ok elapsed
  compared : same_elapsed elapsed expected = ok true
  elapsed_equal : elapsed = expected
  capture_call : PolygonBound.capture bound capture = ok (.Ok owned, afterCapture)
  model_source : model.source = input.source
  model_right : model.right_rate = input.right
  model_left : model.left_rate = input.left
  model_valid : PeriodicAdmission.ValidInput model
  bound_admitted : PolygonCellGuard.Admitted bound
  bound_source : bound.source = model.source
  bound_slabs : bound.slabs = slabs
  bound_inherited : bound.inherited = view.inherited
  bound_rates : bound.rates = Array.make 2#usize
    [view.assessment.audit.right_rate, view.assessment.audit.left_rate]
  correspondence : OwnedPolygon.Correspondence bound owned
  capture_debit : afterCapture.remaining.val + 1 = capture.remaining.val

private theorem execution_from_calls (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound) (input : InputCapture view) (model : reference.transport.periodic.Periodic)
    (bound : PolygonBound) (expected elapsed : reference.history.ElapsedTime)
    (operator : reference.transport.periodic.Periodic.new input.source input.right input.left = ok (.Ok model))
    (polygon_call : Periodic.polygon model slabs view.inherited polygon = ok (.Ok bound, afterPolygon))
    (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO
      view.assessment.duration = ok (.Ok expected))
    (elapsed_called : PolygonBound.elapsed bound = ok elapsed)
    (compared : same_elapsed elapsed expected = ok true)
    (capture_call : PolygonBound.capture bound capture = ok (.Ok owned, afterCapture)) :
    Nonempty (AnalysisExecution view slabs polygon afterPolygon capture afterCapture owned) := by
  have arithmetic_operator := operator
  rw [operator_agrees] at arithmetic_operator
  have valid := PeriodicAdmission.new_spec input.source input.right input.left
    input.source_valid input.right_valid input.left_valid
  simp only [arithmetic_operator, spec_ok] at valid
  rcases valid with ⟨model_source, model_right, model_left, model_valid⟩
  have arithmetic_polygon := polygon_call
  rw [polygon_agrees] at arithmetic_polygon
  obtain ⟨running, bound_same, shape, paid⟩ :=
    PolygonConstruction.evaluate_success_shape model slabs view.inherited polygon afterPolygon bound
      (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon]
        using arithmetic_polygon)
  have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs view.inherited
    polygon afterPolygon bound model_valid.maximum arithmetic_polygon
  have bound_values : bound.source = model.source ∧ bound.slabs = slabs ∧
      bound.inherited = view.inherited ∧ bound.rates = Array.make 2#usize
        [view.assessment.audit.right_rate, view.assessment.audit.left_rate] := by
    rw [bound_same]
    refine ⟨rfl, rfl, rfl, ?_⟩
    change Array.make 2#usize [model.right_rate.bits, model.left_rate.bits] = _
    rw [model_right, model_left, input.right_retained, input.left_retained,
      input.right_bits, input.left_bits]
  have arithmetic_capture := capture_call
  rw [capture_agrees] at arithmetic_capture
  obtain ⟨correspondence, capture_debit⟩ :=
    OwnedPolygon.capture_returned bound bound_admitted capture afterCapture owned arithmetic_capture
  exact ⟨⟨input, model, bound, expected, elapsed, operator, polygon_call, history, elapsed_called,
    compared, compared_equal elapsed expected compared, capture_call, model_source, model_right,
    model_left, model_valid, bound_admitted, bound_values.1, bound_values.2.1,
    bound_values.2.2.1, bound_values.2.2.2, correspondence, capture_debit⟩⟩

/-- Normal success derives structural admission, original input fidelity and reached helper budgets. -/
theorem check_owned_success_returned (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound)
    (actual : IntervalSource.check_owned_analysis view slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture)) :
    Nonempty (AnalysisExecution view slabs polygon afterPolygon capture afterCapture owned) := by
  unfold IntervalSource.check_owned_analysis at actual
  simp! only [reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit, bind_tc_ok] at actual
  obtain ⟨words, words_call, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨buffer, source_call, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨decoded_right, right_call, actual⟩ := bind_returned _ _ _ actual
  cases decoded_right with
  | none => simp only [core.option.Option.unwrap, ofOption] at actual; cases actual
  | some right =>
    simp only [core.option.Option.unwrap, ofOption, bind_tc_ok] at actual
    obtain ⟨decoded_left, left_call, actual⟩ := bind_returned _ _ _ actual
    cases decoded_left with
    | none => cases actual
    | some left =>
      simp only [bind_tc_ok] at actual
      obtain ⟨source, slice_call, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨operator_result, operator_call, actual⟩ := bind_returned _ _ _ actual
      cases operator_result with
      | Err error => cases actual
      | Ok model =>
        obtain ⟨polygon_result, polygon_call, actual⟩ := bind_returned _ _ _ actual
        rcases polygon_result with ⟨polygon_result, reachedPolygon⟩
        cases polygon_result with
        | Err error => cases actual
        | Ok bound =>
          simp! only [reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, bind_tc_ok] at actual
          obtain ⟨history_result, history_call, actual⟩ := bind_returned _ _ _ actual
          cases history_result with
          | Err error => cases actual
          | Ok expected =>
            obtain ⟨elapsed, elapsed_call, actual⟩ := bind_returned _ _ _ actual
            obtain ⟨compared, compare_call, actual⟩ := bind_returned _ _ _ actual
            cases compared with
            | false =>
              simp! only [Bool.false_eq_true, ↓reduceIte, reference.duration.Duration.to_bits,
                bind_tc_ok] at actual
              cases actual
            | true =>
              simp only [↓reduceIte] at actual
              obtain ⟨capture_result, capture_call, actual⟩ := bind_returned _ _ _ actual
              rcases capture_result with ⟨capture_result, reachedCapture⟩
              cases capture_result with
              | Err error => cases actual
              | Ok copied =>
                simp! only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
                rcases actual with ⟨rfl, rfl, rfl⟩
                obtain ⟨input, words_same, buffer_same, right_same, left_same, source_same⟩ :=
                  input_capture_returned view words buffer right left source words_call source_call
                    right_call left_call slice_call
                exact execution_from_calls view slabs polygon reachedPolygon capture reachedCapture copied
                  input model bound expected elapsed
                  (by simpa only [source_same, right_same, left_same] using operator_call)
                  polygon_call history_call elapsed_call compare_call capture_call

theorem check_owned_success_inherited (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (owned : OwnedPolygonBound)
    (actual : IntervalSource.check_owned_analysis view slabs polygon capture =
      ok (.Ok owned, afterPolygon, afterCapture)) : owned.inherited = view.inherited := by
  obtain ⟨run⟩ := check_owned_success_returned view slabs polygon afterPolygon capture afterCapture owned actual
  exact run.correspondence.inherited.trans run.bound_inherited

/-- The actual stage, rather than an independently supplied Lean record, associates both radii. -/
theorem stage_source_radius [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (back : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    staged.radius = owner.radius ∧ staged.radius = staged.source.radius := by
  obtain ⟨run⟩ := Navier.Verification.EpisodeProducer.stage_returned owner target limit rhs afterRhs
    endpoint afterEndpoint staged back actual
  obtain ⟨captured_radius, _⟩ :=
    Navier.Verification.EpisodeProducer.capture_ledger_returned _ _ run.source_call
  refine ⟨run.borrowed.1, ?_⟩
  rw [run.source_retained, captured_radius]
  exact run.borrowed.1

/-- Actual construction and replacement derive the saved owned radius from this same owner. -/
theorem produced_replacement_analysis [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending replaced : PendingGuardedDelay)
    (factoryBack : PendingGuardedDelay → StagedEpisodeDelay)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (replaceBack : AnalysisReturned → PendingGuardedDelay)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (factory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, factoryBack))
    (replaced_call : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, replaceBack, afterPolygon, afterCapture)) :
    ∃ analysis,
      replaced = { pending with phase := .Checked analysis (.Unpaid 0#usize) } ∧
      Nonempty (AnalysisExecution (stagedView staged manifest) slabs polygon afterPolygon capture afterCapture analysis) ∧
      analysis.inherited = staged.radius ∧ analysis.inherited = staged.source.radius ∧
      analysis.inherited = owner.radius := by
  obtain ⟨pending_same, _, _⟩ := pending_from_staged_custody staged manifest request pending factoryBack factory
  obtain ⟨analysis, helper, same, _, _⟩ := replace_success_custody pending slabs polygon afterPolygon
    capture afterCapture replaced replaceBack replaced_call
  have helper_call : IntervalSource.check_owned_analysis (stagedView staged manifest) slabs polygon capture =
      ok (.Ok analysis, afterPolygon, afterCapture) := by simpa only [pending_same] using helper
  obtain ⟨run⟩ := check_owned_success_returned (stagedView staged manifest) slabs polygon afterPolygon
    capture afterCapture analysis helper_call
  have inherited : analysis.inherited = staged.radius := run.correspondence.inherited.trans run.bound_inherited
  obtain ⟨owner_radius, source_radius⟩ := stage_source_radius owner target limit rhs afterRhs endpoint
    afterEndpoint staged stageBack produced
  exact ⟨analysis, same, ⟨run⟩, inherited, inherited.trans source_radius, inherited.trans owner_radius⟩

private theorem array_clone {width : Std.Usize} (value : Array Std.U64 width) :
    core.array.CloneArray.clone core.clone.CloneU64 value = ok value := by
  obtain ⟨cloned, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec core.clone.CloneU64 value (by intros; rfl))
  simpa only [same] using called

private theorem register_clone {width : Std.Usize} (value : reference.Register width) :
    reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.Register.Insts.CoreCloneClone.clone, array_clone, bind_tc_ok]

private theorem amount_clone (value : reference.history.AmountRadius) :
    reference.history.AmountRadius.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.history.AmountRadius.Insts.CoreCloneClone.clone, register_clone, bind_tc_ok]

private theorem elapsed_clone (value : reference.history.ElapsedTime) :
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone value = ok value := by
  simp! only [reference.history.ElapsedTime.Insts.CoreCloneClone.clone, register_clone, bind_tc_ok]

private theorem read_array {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback : α) (index : Std.Usize) (inside : index.val < width.val) :
    Array.index_usize array index = ok (GuardedIntervalCapture.arrayAt array fallback index.val) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec array index (by scalar_tac))
  have bound : index.val < array.val.length := by rw [array.property]; exact inside
  simpa only [GuardedIntervalCapture.arrayAt, List.getElem?_eq_getElem bound,
    Option.getD_some, same] using called

private theorem owned_endpoint (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    OwnedPolygonBound.slab_endpoint owned slab =
      ok (some (PolygonCellGuard.slabAt bound slab.val).endpoint) := by
  have endpoint_call := OwnedPolygon.copied_prefix_slice
    (PolygonCellGuard.slabAt bound slab.val).endpoint
    (OwnedPolygon.slabAt owned.slabs slab.val).endpoint owned.cells
    (by rw [admitted.endpoints slab.val inside, same.cells]; simp only [Slice.len_val, Slice.length])
    (by rw [same.cells]; simpa only [Slice.len_val, Slice.length] using admitted.cells)
    (by simpa only [same.cells, Slice.len_val, Slice.length] using (same.slabs slab.val inside).2)
  unfold OwnedPolygonBound.slab_endpoint
  simp! only [same.count, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array owned.slabs OwnedPolygon.emptySlab slab slot, bind_tc_ok]
  change (do
    let endpoint ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64))
      (OwnedPolygon.slabAt owned.slabs slab.val).endpoint ⟨owned.cells⟩
    ok (some endpoint)) = _
  rw [endpoint_call, bind_tc_ok]

private theorem owned_duration (bound : PolygonBound) (owned : OwnedPolygonBound)
    (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    OwnedPolygonBound.slab_duration owned slab =
      ok (some (PolygonCellGuard.slabAt bound slab.val).duration) := by
  unfold OwnedPolygonBound.slab_duration
  simp! only [same.count, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array owned.slabs OwnedPolygon.emptySlab slab slot, bind_tc_ok]
  change ok (some (OwnedPolygon.slabAt owned.slabs slab.val).duration) = _
  rw [(same.slabs slab.val inside).1]

private theorem owned_charge (bound : PolygonBound) (owned : OwnedPolygonBound)
    (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    OwnedPolygonBound.slab_charge owned slab =
      ok (some (PolygonConstruction.slot bound.charges slab.val)) := by
  simp! only [OwnedPolygonBound.slab_charge, same.count, same.charges,
    if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.charges (NavierArithmeticSource.reference.Register.ZERO 132#usize) slab slot,
    bind_tc_ok]
  rfl

private theorem owned_radius (bound : PolygonBound) (owned : OwnedPolygonBound)
    (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    OwnedPolygonBound.slab_radius owned slab =
      ok (some (PolygonConstruction.slot bound.radii slab.val)) := by
  simp! only [OwnedPolygonBound.slab_radius, same.count, same.radii,
    if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.radii (NavierArithmeticSource.reference.Register.ZERO 132#usize) slab slot,
    bind_tc_ok]
  rfl

private theorem owned_cut (bound : PolygonBound) (owned : OwnedPolygonBound)
    (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    OwnedPolygonBound.slab_cut owned slab =
      ok (some (PolygonConstruction.slot bound.cuts slab.val)) := by
  simp! only [OwnedPolygonBound.slab_cut, same.count, same.cuts,
    if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.cuts (NavierArithmeticSource.reference.Register.ZERO 34#usize) slab slot,
    bind_tc_ok]
  rfl

/-- The actual owned copier follows the established trace of the same constructed bound. -/
theorem owned_slab_trace_called (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (checked final : Array CheckedSlab 8#usize) (frames : Nat)
    (trace : GuardedIntervalCapture.SlabTrace bound slab checked final frames) :
    capture_owned_slabs_from owned slab checked = ok final := by
  induction trace with
  | terminal slab checked finished =>
    rw [capture_owned_slabs_from.eq_def]
    simp only [OwnedPolygonBound.slab_count, same.count, bind_tc_ok, if_pos finished]
  | next slab next checked final endpoint endpoint_frames frames inside slot endpoint_trace added advanced rest ih =>
    have endpoint_called := GuardedIntervalCapture.endpoint_trace_called _ _ _ _ _ endpoint_trace
    have target : Array.index_mut_usize checked slab =
        ok (GuardedIntervalCapture.checkedAt checked slab.val, checked.set slab) := by
      simp only [Array.index_mut_usize, read_array checked GuardedIntervalCapture.zeroSlab slab slot,
        bind_tc_ok]
      rfl
    rw [capture_owned_slabs_from.eq_def]
    simp! only [OwnedPolygonBound.slab_count, same.count, bind_tc_ok,
      if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac), target,
      owned_duration bound owned same slab inside slot, reference.duration.Duration.to_bits,
      owned_endpoint bound owned admitted same slab inside slot,
      owned_charge bound owned same slab inside slot, owned_radius bound owned same slab inside slot,
      owned_cut bound owned same slab inside slot, core.option.Option.unwrap, ofOption,
      register_clone, amount_clone, elapsed_clone, added]
    change (do
      let copied_endpoint ← capture_endpoint_from (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (GuardedIntervalCapture.checkedAt checked slab.val).endpoint
      capture_owned_slabs_from owned next
        (checked.set slab (GuardedIntervalCapture.capturedSlab bound slab.val copied_endpoint))) = ok final
    rw [endpoint_copy_agrees, endpoint_called, bind_tc_ok]
    exact ih

/-- Successful actual copying retains every slab and all unused zero slots. -/
theorem capture_owned_slabs_custody (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (slab : Std.Usize) (checked final : Array CheckedSlab 8#usize)
    (actual : capture_owned_slabs_from owned slab checked = ok final) :
    GuardedIntervalCapture.SlabsCopied bound slab.val checked final := by
  obtain ⟨copied, frames, _, trace, custody, _⟩ :=
    GuardedIntervalCapture.capture_slabs_spec bound slab checked admitted
  have called := owned_slab_trace_called bound owned admitted same slab checked copied frames trace
  have identical : copied = final := by simpa only [Result.ok.injEq] using called.symm.trans actual
  simpa only [identical] using custody

/-- Derived structural admission and copy correspondence make actual owned capture total. -/
theorem capture_owned_total (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned) :
    ∃ interval, GuardedInterval.capture_owned staged manifest owned = ok interval := by
  obtain ⟨checked, frames, _, trace, _, _⟩ := GuardedIntervalCapture.capture_slabs_spec bound 0#usize
    (Array.repeat 8#usize GuardedIntervalCapture.zeroSlab) admitted
  have called := owned_slab_trace_called bound owned admitted same 0#usize _ checked frames trace
  simp! only [GuardedIntervalCapture.zeroSlab, NavierArithmeticSource.reference.Register.ZERO] at called
  refine ⟨⟨{ staged.source with radius := owned.inherited }, owned.rates,
    staged.prepared.assessment.duration.bits, manifest, checked, owned.count⟩, ?_⟩
  simp! only [GuardedInterval.capture_owned, called, snapshot_agrees,
    GuardedIntervalCapture.capture_snapshot_spec, OwnedPolygonBound.impl.inherited, amount_clone,
    OwnedPolygonBound.rate_bits, PreparedAuditedDelay.impl.assessment,
    reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
    reference.duration.Duration.to_bits, OwnedPolygonBound.slab_count, bind_tc_ok]

/-- Normal capture retains exact metadata and names the actual slab-copy result. -/
theorem capture_owned_returned (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (interval : GuardedInterval)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    interval.source = { staged.source with radius := owned.inherited } ∧
    interval.manifest = manifest ∧ interval.rates = owned.rates ∧
    interval.duration = staged.prepared.assessment.duration.bits ∧ interval.count = owned.count ∧
    capture_owned_slabs_from owned 0#usize (Array.repeat 8#usize GuardedIntervalCapture.zeroSlab) =
      ok interval.slabs := by
  unfold GuardedInterval.capture_owned at actual
  obtain ⟨checked, slab_call, actual⟩ := bind_returned _ _ _ actual
  simp! only [snapshot_agrees, GuardedIntervalCapture.capture_snapshot_spec,
    OwnedPolygonBound.impl.inherited, amount_clone, OwnedPolygonBound.rate_bits,
    PreparedAuditedDelay.impl.assessment, reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration,
    reference.duration.Duration.to_bits, OwnedPolygonBound.slab_count, bind_tc_ok, Result.ok.injEq] at actual
  subst interval
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simpa! only [GuardedIntervalCapture.zeroSlab, NavierArithmeticSource.reference.Register.ZERO] using slab_call

/-- Metadata and copied slab evidence refer to this same captured owned bound. -/
structure OwnedReceiptCustody (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound) (interval : GuardedInterval) : Prop where
  source : interval.source = { staged.source with radius := owned.inherited }
  manifest_retained : interval.manifest = manifest
  rates : interval.rates = bound.rates
  duration : interval.duration = staged.prepared.assessment.duration.bits
  count : interval.count = Slice.len bound.slabs
  slabs : GuardedIntervalCapture.SlabsCopied bound 0
    (Array.repeat 8#usize GuardedIntervalCapture.zeroSlab) interval.slabs

theorem capture_owned_same_bound (staged : StagedEpisodeDelay) (manifest : Manifest)
    (owned : OwnedPolygonBound) (bound : PolygonBound) (interval : GuardedInterval)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : GuardedInterval.capture_owned staged manifest owned = ok interval) :
    OwnedReceiptCustody staged manifest owned bound interval := by
  obtain ⟨source, manifest_retained, rates, duration, count, called⟩ :=
    capture_owned_returned staged manifest owned interval actual
  exact ⟨source, manifest_retained, rates.trans same.rates, duration, count.trans same.count,
    capture_owned_slabs_custody bound owned admitted same 0#usize _ interval.slabs called⟩

/-- The actual successful stage, factory, replacement and capture preserve the full original source. -/
theorem produced_replacement_capture_custody [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending replaced : PendingGuardedDelay)
    (factoryBack : PendingGuardedDelay → StagedEpisodeDelay)
    (slabs : Slice PolygonSlab) (polygon afterPolygon : PolygonBudget)
    (capture afterCapture : PolygonCaptureBudget) (replaceBack : AnalysisReturned → PendingGuardedDelay)
    (analysis : OwnedPolygonBound) (checkpoint : ManifestCheckpoint) (interval : GuardedInterval)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (factory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, factoryBack))
    (replaced_call : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, replaceBack, afterPolygon, afterCapture))
    (selected : replaced.phase = .Checked analysis checkpoint)
    (captured : GuardedInterval.capture_owned staged manifest analysis = ok interval) :
    ∃ run : AnalysisExecution (stagedView staged manifest) slabs polygon afterPolygon capture afterCapture analysis,
      analysis.inherited = staged.radius ∧ analysis.inherited = staged.source.radius ∧
      analysis.inherited = owner.radius ∧
      OwnedReceiptCustody staged manifest analysis run.bound interval ∧
      interval.source = staged.source := by
  obtain ⟨saved, returned, ⟨run⟩, staged_radius, source_radius, owner_radius⟩ :=
    produced_replacement_analysis owner target limit rhs afterRhs endpoint afterEndpoint staged stageBack
      manifest request pending replaced factoryBack slabs polygon afterPolygon capture afterCapture replaceBack
      produced factory replaced_call
  have phase : PendingPhase.Checked saved (.Unpaid 0#usize) = .Checked analysis checkpoint := by
    simpa only [returned] using selected
  have identical : saved = analysis := (PendingPhase.Checked.inj phase).1
  subst saved
  have custody := capture_owned_same_bound staged manifest analysis run.bound interval
    run.bound_admitted run.correspondence captured
  refine ⟨run, staged_radius, source_radius, owner_radius, custody, ?_⟩
  rw [custody.source, source_radius]

end Navier.Verification.OwnedAnalysis

/-- info: 'Navier.Verification.OwnedAnalysis.operator_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.operator_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.decode_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.decode_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.words_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.words_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.source_copy_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.source_copy_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.zero_operand_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.zero_operand_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.endpoint_copy_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.endpoint_copy_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.snapshot_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.snapshot_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.comparison_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.comparison_agrees
/-- info: 'Navier.Verification.OwnedAnalysis.audit_words_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.audit_words_returned
/-- info: 'Navier.Verification.OwnedAnalysis.source_copy_returned_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.source_copy_returned_trace
/-- info: 'Navier.Verification.OwnedAnalysis.input_capture_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.input_capture_returned
/-- info: 'Navier.Verification.OwnedAnalysis.check_owned_success_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.check_owned_success_returned
/-- info: 'Navier.Verification.OwnedAnalysis.check_owned_success_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.check_owned_success_inherited
/-- info: 'Navier.Verification.OwnedAnalysis.stage_source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.stage_source_radius
/-- info: 'Navier.Verification.OwnedAnalysis.produced_replacement_analysis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.produced_replacement_analysis
/-- info: 'Navier.Verification.OwnedAnalysis.owned_slab_trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.owned_slab_trace_called
/-- info: 'Navier.Verification.OwnedAnalysis.capture_owned_slabs_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.capture_owned_slabs_custody
/-- info: 'Navier.Verification.OwnedAnalysis.capture_owned_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.capture_owned_total
/-- info: 'Navier.Verification.OwnedAnalysis.capture_owned_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.capture_owned_returned
/-- info: 'Navier.Verification.OwnedAnalysis.capture_owned_same_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.capture_owned_same_bound
/-- info: 'Navier.Verification.OwnedAnalysis.produced_replacement_capture_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedAnalysis.produced_replacement_capture_custody
