import Navier.Arithmetic.GuardedIntervalCapture
import Navier.Arithmetic.ManifestGuard

/-!
The complete emitted interval checker retains its original source capture,
operator, polygon, duration and manifest calls, and then captures that same bound.
The emitted owning constructor and post-stage commit preserve that association.
Physical-family coverage, a common closed cut, DelayAccuracy, public staging
and staged ledger coherence remain separate outer obligations.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedIntervalCapture
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open hybrid.reference_episode hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.GuardedInterval

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Returned := core.result.Result hybrid.reference_episode.guarded.GuardedInterval GuardedDelayError

def analysisAt (slabs : Slice PolygonSlab) (index : Nat) : PolygonSlab :=
  PolygonConstructionAdmission.slabAt
    ⟨⟨[], by scalar_tac⟩, Array.repeat 2#usize 0#u64, slabs, reference.Register.ZERO 132#usize⟩ index

/-- Value validity enables totality; structural and arithmetic refusals remain observable. -/
structure Admitted (view : IntervalSource) (slabs : Slice PolygonSlab) : Prop where
  cells : view.assessment.audit.cells.val ≤ 64
  source : ∀ index, index < view.assessment.audit.cells.val →
    Word.exponent (arrayAt view.assessment.audit.source 0#u64 index) < 2047
  right : Word.exponent view.assessment.audit.right_rate < 2047
  left : Word.exponent view.assessment.audit.left_rate < 2047
  duration : Duration.Valid view.assessment.duration
  slabs : ∀ index, index < slabs.val.length →
    PeriodicReference.ValidValues (analysisAt slabs index).endpoint.val ∧ Duration.Valid (analysisAt slabs index).duration
  manifest : ManifestGuard.Admitted view.manifest

private theorem range_slice {α : Type} {width : Std.Usize} (array : Array α width)
    (count : Std.Usize) (bounded : count.val ≤ width.val) :
    ∃ slice, core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) array ⟨count⟩ = ok slice ∧
      slice.val = array.val.take count.val ∧ slice.val.length = count.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨slice, called, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨count⟩ array.to_slice (by simpa using bounded))
  exact ⟨slice, called, by simpa only [Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] using values,
    by simpa only [Slice.length] using length⟩

private theorem prefix_at {α : Type} {width : Std.Usize} (array : Array α width)
    (slice : Slice α) (fallback : α) (count index : Nat)
    (values : slice.val = array.val.take count) (inside : index < count) :
    (slice.val[index]?).getD fallback = arrayAt array fallback index := by
  simp only [values, List.getElem?_take_of_lt inside, arrayAt]

theorem audit_words_spec (audit : reference.transport.periodic.audit.Audit) (bounded : audit.cells.val ≤ 64) :
    ∃ words, reference.transport.periodic.audit.Audit.words audit = ok words ∧
      words.source.val = audit.source.val.take audit.cells.val ∧ words.source.val.length = audit.cells.val ∧
      words.derivative.val = audit.derivative.val.take audit.cells.val ∧ words.derivative.val.length = audit.cells.val ∧
      words.right_rate = audit.right_rate ∧ words.left_rate = audit.left_rate := by
  obtain ⟨source, source_call, source_values, source_length⟩ := range_slice audit.source audit.cells bounded
  obtain ⟨derivative, derivative_call, derivative_values, derivative_length⟩ := range_slice audit.derivative audit.cells bounded
  refine ⟨⟨source, derivative, audit.right_rate, audit.left_rate⟩, ?_, source_values, source_length,
    derivative_values, derivative_length, rfl, rfl⟩
  simp only [reference.transport.periodic.audit.Audit.words, source_call, derivative_call, bind_tc_ok]

/-- Evidence names actual read/capture/decode/range calls, with original assessed bits. -/
structure InputCapture (view : IntervalSource) where
  words : reference.rhs.Words
  buffer : Array FiniteBinary64 64#usize
  right : FiniteBinary64
  left : FiniteBinary64
  source : Slice FiniteBinary64
  words_called : reference.transport.periodic.audit.Audit.words view.assessment.audit = ok words
  words_source : words.source.val = view.assessment.audit.source.val.take view.assessment.audit.cells.val
  words_length : words.source.val.length = view.assessment.audit.cells.val
  right_bits : words.right_rate = view.assessment.audit.right_rate
  left_bits : words.left_rate = view.assessment.audit.left_rate
  source_called : capture_source_from words.source 0#usize (Array.repeat 64#usize FiniteBinary64.ZERO) = ok buffer
  copied : SourceCopied words.source (0#usize).val (Array.repeat 64#usize FiniteBinary64.ZERO) buffer
  right_called : FiniteBinary64.from_bits words.right_rate = ok (some right)
  left_called : FiniteBinary64.from_bits words.left_rate = ok (some left)
  sliced : core.array.Array.index
    (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64)) buffer ⟨Slice.len words.source⟩ = ok source
  source_values : source.val = buffer.val.take words.source.val.length
  source_length : source.val.length = words.source.val.length
  source_valid : PeriodicReference.ValidValues source.val
  right_valid : FiniteOperand.Valid right
  left_valid : FiniteOperand.Valid left
  right_retained : right.bits = words.right_rate
  left_retained : left.bits = words.left_rate

theorem input_capture_spec (self : IntervalSource) (slabs : Slice PolygonSlab) (admitted : Admitted self slabs) :
    Nonempty (InputCapture self) := by
  obtain ⟨words, words_called, source_values, source_length, derivative_values, derivative_length, right_bits, left_bits⟩ :=
    audit_words_spec self.assessment.audit admitted.cells
  have finite : FiniteWords words.source := by
    intro index inside
    have original := prefix_at self.assessment.audit.source words.source 0#u64 self.assessment.audit.cells.val
      index source_values (by omega)
    change Word.exponent ((words.source.val[index]?).getD 0#u64) < 2047
    rw [original]
    exact admitted.source index (by omega)
  obtain ⟨buffer, frames, source_called, source_trace, copied, bounded_frames⟩ :=
    capture_source_spec words.source 0#usize (Array.repeat 64#usize FiniteBinary64.ZERO) (by have bounded := admitted.cells; omega) finite
  obtain ⟨right, right_called, right_retained, right_valid⟩ := FiniteOperand.admitted words.right_rate (by rw [right_bits]; exact admitted.right)
  obtain ⟨left, left_called, left_retained, left_valid⟩ := FiniteOperand.admitted words.left_rate (by rw [left_bits]; exact admitted.left)
  obtain ⟨source, sliced, captured_values, captured_length⟩ := range_slice buffer (Slice.len words.source) (by scalar_tac)
  have captured_values' : source.val = buffer.val.take words.source.val.length := by simpa only [Slice.len_val, Slice.length] using captured_values
  have captured_length' : source.val.length = words.source.val.length := by simpa only [Slice.len_val, Slice.length] using captured_length
  have source_valid : PeriodicReference.ValidValues source.val := by
    intro index inside
    have active : index < words.source.val.length := by omega
    have original := prefix_at buffer source FiniteBinary64.ZERO words.source.val.length index captured_values' active
    have in_source : (source.val[index]?).getD FiniteBinary64.ZERO = source.val[index] := by
      simp only [List.getElem?_eq_getElem inside, Option.getD_some]
    have valid := (copied.decoded index (by scalar_tac) active).2.2
    change FiniteOperand.Valid (arrayAt buffer FiniteBinary64.ZERO index) at valid
    rw [← original, in_source] at valid
    exact valid
  exact ⟨⟨words, buffer, right, left, source, words_called, source_values, source_length, right_bits, left_bits,
    source_called, copied, right_called, left_called, sliced, captured_values', captured_length',
    source_valid, right_valid, left_valid, right_retained, left_retained⟩⟩

private theorem bound_elapsed_spec (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound) :
    ∃ elapsed, PolygonBound.elapsed bound = ok elapsed ∧
      elapsed = PolygonConstruction.slot bound.cuts (bound.slabs.val.length - 1) := by
  obtain ⟨last, subtracted, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len bound.slabs) (y := 1#usize) (by have lower := admitted.nonempty; scalar_tac))
  have last_value : last.val = bound.slabs.val.length - 1 := by scalar_tac
  obtain ⟨elapsed, read, same⟩ := spec_imp_exists (Array.index_usize_spec bound.cuts last (by have small := admitted.slabs; scalar_tac))
  refine ⟨elapsed, ?_, ?_⟩
  · simp only [PolygonBound.elapsed, subtracted, read, bind_tc_ok]
  · have inside : last.val < bound.cuts.val.length := by have small := admitted.slabs; scalar_tac
    simp only [PolygonConstruction.slot, ← last_value, List.getElem?_eq_getElem inside, Option.getD_some, same]

private theorem manifest_clone (manifest : Manifest) : Manifest.Insts.CoreCloneClone.clone manifest = ok manifest := by
  obtain ⟨entries, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec CellDelayBoundary.Insts.CoreCloneClone manifest.entries (by intros; rfl))
  rw [← same] at called
  simp only [Manifest.Insts.CoreCloneClone.clone, called, core.clone.impls.CloneUsize.clone, lift, bind_tc_ok]

def receipt (self : IntervalSource) (slabs : Slice PolygonSlab) (bound : PolygonBound)
    (checked : Array CheckedSlab 8#usize) : hybrid.reference_episode.guarded.GuardedInterval :=
  ⟨self.snapshot, bound.rates, self.assessment.duration.bits, self.manifest, checked, Slice.len slabs⟩

/-- Ordered branch evidence of the complete actual checker, with both retained budgets. -/
inductive Trace (self : IntervalSource) (slabs : Slice PolygonSlab) (polygon_budget : PolygonBudget)
    (guard_budget : CellGuardBudget) : Returned → PolygonBudget → CellGuardBudget → Prop
  | operator (capture : InputCapture self) (error : reference.transport.periodic.InputError)
      (called : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Err error)) :
      Trace self slabs polygon_budget guard_budget (.Err (.Operator error)) polygon_budget guard_budget
  | polygon (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (error : PolygonError) (updated : PolygonBudget)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (called : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Err error, updated)) :
      Trace self slabs polygon_budget guard_budget (.Err (.Polygon error)) updated guard_budget
  | history (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (error : reference.history.HistoryError)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
      (called : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Err error)) :
      Trace self slabs polygon_budget guard_budget (.Err (.DurationHistory error)) updated guard_budget
  | mismatch (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
      (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Ok expected))
      (elapsed_called : PolygonBound.elapsed bound = ok elapsed)
      (compared : same_elapsed elapsed expected = ok false) :
      Trace self slabs polygon_budget guard_budget (.Err (.DurationMismatch self.assessment.duration.bits)) updated guard_budget
  | guard (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (entry : Std.Usize) (error : CellGuardError) (final : CellGuardBudget)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
      (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Ok expected))
      (elapsed_called : PolygonBound.elapsed bound = ok elapsed)
      (compared : same_elapsed elapsed expected = ok true)
      (called : Manifest.check_bound self.manifest bound guard_budget = ok (.Err (.Guard entry error), final)) :
      Trace self slabs polygon_budget guard_budget (.Err (.Guard entry error)) updated final
  | unresolved (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (entry slab : Std.Usize) (final : CellGuardBudget)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
      (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Ok expected))
      (elapsed_called : PolygonBound.elapsed bound = ok elapsed)
      (compared : same_elapsed elapsed expected = ok true)
      (called : Manifest.check_bound self.manifest bound guard_budget = ok (.Err (.Unresolved entry slab), final)) :
      Trace self slabs polygon_budget guard_budget (.Err (.Unresolved entry slab)) updated final
  | success (capture : InputCapture self) (model : reference.transport.periodic.Periodic)
      (bound : PolygonBound) (updated : PolygonBudget) (expected elapsed : reference.history.ElapsedTime)
      (checked : Array CheckedSlab 8#usize) (final : CellGuardBudget)
      (operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model))
      (polygon : Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated))
      (history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO self.assessment.duration = ok (.Ok expected))
      (elapsed_called : PolygonBound.elapsed bound = ok elapsed)
      (compared : same_elapsed elapsed expected = ok true)
      (manifest : Manifest.check_bound self.manifest bound guard_budget = ok (.Ok (), final))
      (slabs_called : capture_slabs_from bound 0#usize (Array.repeat 8#usize zeroSlab) = ok checked) :
      Trace self slabs polygon_budget guard_budget (.Ok (receipt self slabs bound checked)) updated final

theorem trace_called (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (trace : Trace self slabs polygon_budget guard_budget returned updated final) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (returned, updated, final) := by
  cases trace with
  | operator capture error called =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, called, bind_tc_ok]
  | polygon capture model error updated operator called =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, called, bind_tc_ok]
  | history capture model bound updated error operator polygon called =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, polygon,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, called, bind_tc_ok]
  | mismatch capture model bound updated expected elapsed operator polygon history elapsed_called compared =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, polygon,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, history, elapsed_called,
      compared, reference.duration.Duration.to_bits, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | guard capture model bound updated expected elapsed entry error final operator polygon history elapsed_called compared called =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, polygon,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, history, elapsed_called,
      compared, called, bind_tc_ok, ↓reduceIte]
  | unresolved capture model bound updated expected elapsed entry slab final operator polygon history elapsed_called compared called =>
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, polygon,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, history, elapsed_called,
      compared, called, bind_tc_ok, ↓reduceIte]
  | success capture model bound updated expected elapsed checked final operator polygon history elapsed_called compared manifest slabs_called =>
    have captured : capture_slabs_from bound 0#usize
        (Array.repeat 8#usize ⟨0#u64, Array.repeat 64#usize 0#u64,
          ⟨Array.repeat 132#usize 0#u64⟩, ⟨Array.repeat 132#usize 0#u64⟩, ⟨Array.repeat 34#usize 0#u64⟩⟩) = ok checked := by
      simpa only [zeroSlab, reference.Register.ZERO] using slabs_called
    simp! only [IntervalSource.check_interval, reference.transport.periodic.audit.endpoint.EndpointReport.impl.audit,
      capture.words_called, capture.source_called, capture.right_called, capture.left_called,
      core.option.Option.unwrap, ofOption, capture.sliced, operator, polygon,
      reference.transport.periodic.audit.endpoint.EndpointReport.impl.duration, history, elapsed_called,
      compared, manifest, captured, capture_snapshot_spec, PolygonBound.rate_bits,
      reference.duration.Duration.to_bits, manifest_clone, receipt, bind_tc_ok, ↓reduceIte]

private theorem coherent_slabs (self : IntervalSource) (slabs : Slice PolygonSlab)
    (admitted : Admitted self slabs) (model : reference.transport.periodic.Periodic) :
    PolygonConstruction.CoherentSlabs (PolygonConstructionAdmission.originalInput model slabs self.inherited) :=
  admitted.slabs

private theorem operator_valid (self : IntervalSource) (capture : InputCapture self)
    (model : reference.transport.periodic.Periodic)
    (called : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model)) :
    model.source = capture.source ∧ model.right_rate = capture.right ∧ model.left_rate = capture.left ∧
      PeriodicAdmission.ValidInput model := by
  have checked := PeriodicAdmission.new_spec capture.source capture.right capture.left
    capture.source_valid capture.right_valid capture.left_valid
  simpa only [called, spec_ok] using checked

/-- Derives complete actual branch evidence from admitted original values. -/
theorem check_interval_spec (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget : PolygonBudget) (guard_budget : CellGuardBudget) (admitted : Admitted self slabs) :
    ∃ returned updated final,
      IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (returned, updated, final) ∧
      Trace self slabs polygon_budget guard_budget returned updated final := by
  obtain ⟨capture⟩ := input_capture_spec self slabs admitted
  obtain ⟨operator_result, operator_called, operator_meaning⟩ := spec_imp_exists
    (PeriodicAdmission.new_spec capture.source capture.right capture.left capture.source_valid capture.right_valid capture.left_valid)
  cases operator_result with
  | Err error =>
    have trace := Trace.operator (slabs := slabs) (polygon_budget := polygon_budget) (guard_budget := guard_budget) capture error operator_called
    exact ⟨.Err (.Operator error), polygon_budget, guard_budget, trace_called _ _ _ _ _ _ _ trace, trace⟩
  | Ok model =>
    obtain ⟨source_same, right_same, left_same, valid_model⟩ := operator_meaning
    obtain ⟨polygon_result, polygon_called, polygon_meaning⟩ := spec_imp_exists
      (PolygonConstruction.public_polygon_spec model slabs self.inherited polygon_budget valid_model (coherent_slabs self slabs admitted model))
    rcases polygon_result with ⟨polygon_result, updated⟩
    cases polygon_result with
    | Err error =>
      have trace := Trace.polygon (guard_budget := guard_budget) capture model error updated operator_called polygon_called
      exact ⟨.Err (.Polygon error), updated, guard_budget, trace_called _ _ _ _ _ _ _ trace, trace⟩
    | Ok bound =>
      have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited
        polygon_budget updated bound valid_model.maximum polygon_called
      obtain ⟨history_result, history_called, history_meaning⟩ := spec_imp_exists
        (HistoryDelay.elapsed_after_delay_spec reference.history.ElapsedTime.ZERO self.assessment.duration admitted.duration)
      cases history_result with
      | Err error =>
        have trace := Trace.history (guard_budget := guard_budget) capture model bound updated error operator_called polygon_called history_called
        exact ⟨.Err (.DurationHistory error), updated, guard_budget, trace_called _ _ _ _ _ _ _ trace, trace⟩
      | Ok expected =>
        obtain ⟨elapsed, elapsed_called, elapsed_slot⟩ := bound_elapsed_spec bound bound_admitted
        obtain ⟨comparison, frames, compared, comparison_trace, frame_bound, equal⟩ := same_elapsed_spec elapsed expected
        cases comparison with
        | false =>
          have trace := Trace.mismatch (guard_budget := guard_budget) capture model bound updated expected elapsed
            operator_called polygon_called history_called elapsed_called compared
          exact ⟨.Err (.DurationMismatch self.assessment.duration.bits), updated, guard_budget,
            trace_called _ _ _ _ _ _ _ trace, trace⟩
        | true =>
          obtain ⟨manifest_result, final, manifest_frames, manifest_called, manifest_trace, manifest_bound⟩ :=
            ManifestGuard.check_bound_spec self.manifest bound guard_budget admitted.manifest.bounded bound_admitted
          cases manifest_result with
          | Err error =>
            cases error with
            | Guard entry error =>
              have trace := Trace.guard capture model bound updated expected elapsed entry error final
                operator_called polygon_called history_called elapsed_called compared manifest_called
              exact ⟨.Err (.Guard entry error), updated, final, trace_called _ _ _ _ _ _ _ trace, trace⟩
            | Unresolved entry slab =>
              have trace := Trace.unresolved capture model bound updated expected elapsed entry slab final
                operator_called polygon_called history_called elapsed_called compared manifest_called
              exact ⟨.Err (.Unresolved entry slab), updated, final, trace_called _ _ _ _ _ _ _ trace, trace⟩
          | Ok accepted_unit =>
            cases accepted_unit
            obtain ⟨checked, capture_frames, slabs_called, slabs_trace, slabs_copied, slabs_bound⟩ :=
              capture_slabs_spec bound 0#usize (Array.repeat 8#usize zeroSlab) bound_admitted
            have trace := Trace.success capture model bound updated expected elapsed checked final
              operator_called polygon_called history_called elapsed_called compared manifest_called slabs_called
            exact ⟨.Ok (receipt self slabs bound checked), updated, final, trace_called _ _ _ _ _ _ _ trace, trace⟩

theorem actual_check_trace (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (returned, updated, final)) :
    Trace self slabs polygon_budget guard_budget returned updated final := by
  obtain ⟨actual, after_polygon, after_guard, actual_call, trace⟩ := check_interval_spec self slabs polygon_budget guard_budget admitted
  have identities : actual = returned ∧ after_polygon = updated ∧ after_guard = final := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual_call.symm.trans called
  rcases identities with ⟨rfl, rfl, rfl⟩
  exact trace

theorem check_interval_no_runtime_failure (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget : PolygonBudget) (guard_budget : CellGuardBudget) (admitted : Admitted self slabs) (error : Aeneas.Std.Error) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget ≠ .fail error := by
  obtain ⟨returned, updated, final, called, trace⟩ := check_interval_spec self slabs polygon_budget guard_budget admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem check_interval_no_divergence (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget : PolygonBudget) (guard_budget : CellGuardBudget) (admitted : Admitted self slabs) :
    IntervalSource.check_interval self slabs polygon_budget guard_budget ≠ .div := by
  obtain ⟨returned, updated, final, called, trace⟩ := check_interval_spec self slabs polygon_budget guard_budget admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

def BeforeManifest : Returned → Prop
  | .Err (.Operator _) | .Err (.Polygon _) | .Err (.DurationHistory _) | .Err (.DurationMismatch _) => True
  | _ => False

theorem trace_guard_budget_before_manifest (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (trace : Trace self slabs polygon_budget guard_budget returned updated final) (before : BeforeManifest returned) :
    final = guard_budget := by
  cases trace <;> simp only [BeforeManifest] at before
  all_goals first | contradiction | rfl

def PolygonAccounting (original updated : PolygonBudget) (returned : Returned) : Prop :=
  match returned with
  | .Err (.Operator _) => updated = original
  | _ => if original.remaining = 0#usize then returned = .Err (.Polygon .Exhausted) ∧ updated = original
      else PolygonConstructionAdmission.Paid original updated

private theorem successful_polygon_paid (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (original updated : PolygonBudget) (bound : PolygonBound)
    (called : Periodic.polygon model slabs inherited original = ok (.Ok bound, updated)) :
    original.remaining ≠ 0#usize ∧ PolygonConstructionAdmission.Paid original updated := by
  have paid := PolygonConstruction.retained_debit model slabs inherited original updated (.Ok bound)
    (by simpa only [Periodic.polygon] using called)
  by_cases empty : original.remaining = 0#usize
  · simp only [if_pos empty, reduceCtorEq, false_and] at paid
  · exact ⟨empty, by simpa only [if_neg empty] using paid⟩

theorem trace_polygon_accounting (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (trace : Trace self slabs polygon_budget guard_budget returned updated final) :
    PolygonAccounting polygon_budget updated returned := by
  cases trace with
  | operator => rfl
  | polygon capture model error updated operator called =>
    have paid := PolygonConstruction.retained_debit model slabs self.inherited polygon_budget updated (.Err error)
      (by simpa only [Periodic.polygon] using called)
    by_cases empty : polygon_budget.remaining = 0#usize
    · simp only [if_pos empty, core.result.Result.Err.injEq] at paid
      simp only [PolygonAccounting, if_pos empty]
      exact ⟨by rw [paid.1], paid.2⟩
    · simpa only [PolygonAccounting, if_neg empty] using paid
  | history capture model bound updated error operator polygon called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | mismatch capture model bound updated expected elapsed operator polygon history elapsed_called compared =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | guard capture model bound updated expected elapsed entry error final operator polygon history elapsed_called compared called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | unresolved capture model bound updated expected elapsed entry slab final operator polygon history elapsed_called compared called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon
    simpa only [PolygonAccounting, if_neg nonempty] using paid
  | success capture model bound updated expected elapsed checked final operator polygon history elapsed_called compared manifest slabs_called =>
    obtain ⟨nonempty, paid⟩ := successful_polygon_paid _ _ _ _ _ _ polygon
    simpa only [PolygonAccounting, if_neg nonempty] using paid

theorem captured_original_words (self : IntervalSource) (capture : InputCapture self) :
    capture.source.val.length = self.assessment.audit.cells.val ∧
      (∀ index, (inside : index < capture.source.val.length) →
        capture.source.val[index].bits = arrayAt self.assessment.audit.source 0#u64 index) ∧
      capture.right.bits = self.assessment.audit.right_rate ∧ capture.left.bits = self.assessment.audit.left_rate := by
  refine ⟨capture.source_length.trans capture.words_length, ?_,
    capture.right_retained.trans capture.right_bits, capture.left_retained.trans capture.left_bits⟩
  intro index inside
  have active : index < capture.words.source.val.length := by rw [← capture.source_length]; exact inside
  have from_buffer := prefix_at capture.buffer capture.source FiniteBinary64.ZERO capture.words.source.val.length
    index capture.source_values active
  have retained : sourceAt capture.buffer index = capture.source.val[index] := by
    change arrayAt capture.buffer FiniteBinary64.ZERO index = capture.source.val[index]
    rw [← from_buffer, List.getElem?_eq_getElem inside, Option.getD_some]
  have decoded := (capture.copied.decoded index (by scalar_tac) active).2.1
  rw [retained] at decoded
  exact decoded.trans (prefix_at self.assessment.audit.source capture.words.source 0#u64
    self.assessment.audit.cells.val index capture.words_source (by rw [← capture.words_length]; exact active))

structure ReceiptCustody (view : IntervalSource) (slabs : Slice PolygonSlab) (bound : PolygonBound)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) : Prop where
  source : interval.source = view.snapshot
  rates : interval.rates = bound.rates
  duration : interval.duration = view.assessment.duration.bits
  manifest : interval.manifest = view.manifest
  count : interval.count = Slice.len slabs
  slabs : SlabsCopied bound (0#usize).val (Array.repeat 8#usize zeroSlab) interval.slabs
  unused : ∀ index, bound.slabs.val.length ≤ index → index < 8 → checkedAt interval.slabs index = zeroSlab
  endpoint_unused : ∀ slab, slab < bound.slabs.val.length → ∀ cell,
    (PolygonCellGuard.slabAt bound slab).endpoint.val.length ≤ cell → cell < 64 →
    endpointAt (checkedAt interval.slabs slab).endpoint cell = 0#u64

/-- One same-bound witness supplies numerical construction, duration, all guards and receipt custody. -/
structure SuccessMeaning (view : IntervalSource) (slabs : Slice PolygonSlab)
    (original updated : PolygonBudget) (budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (capture : InputCapture view)
    (model : reference.transport.periodic.Periodic) (bound : PolygonBound)
    (expected elapsed : reference.history.ElapsedTime) : Prop where
  operator : reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model)
  polygon : Periodic.polygon model slabs view.inherited original = ok (.Ok bound, updated)
  model_valid : PeriodicAdmission.ValidInput model
  bound_admitted : PolygonCellGuard.Admitted bound
  constructed : PolygonConstruction.Constructed (PolygonConstructionAdmission.originalInput model slabs view.inherited) bound
  paid : PolygonConstructionAdmission.Paid original updated
  bound_source : bound.source = model.source
  bound_slabs : bound.slabs = slabs
  bound_inherited : bound.inherited = view.inherited
  bound_rates : bound.rates = Array.make 2#usize [view.assessment.audit.right_rate, view.assessment.audit.left_rate]
  history : reference.history.delay.ElapsedTime.after_delay reference.history.ElapsedTime.ZERO view.assessment.duration = ok (.Ok expected)
  elapsed_called : PolygonBound.elapsed bound = ok elapsed
  elapsed_equal : elapsed = expected
  duration : denote elapsed = Word.magnitude view.assessment.duration.bits
  total_duration : PolygonConstruction.timePrefix (PolygonConstructionAdmission.originalInput model slabs view.inherited)
    slabs.val.length = Word.magnitude view.assessment.duration.bits
  manifest : Manifest.check_bound view.manifest bound budget = ok (.Ok (), final)
  guard_debit : final.remaining.val + view.manifest.count.val = budget.remaining.val
  original_entries : ∀ index, index < view.manifest.count.val → ∀ slab, slab < bound.slabs.val.length →
    PolygonCellGuard.cellUpper bound (ManifestGuard.boundaryAt view.manifest index).cell slab <
      PolygonCellGuard.wordValue (ManifestGuard.boundaryAt view.manifest index).threshold.bits
  receipt : ReceiptCustody view slabs bound interval

private theorem compared_equal (elapsed expected : reference.history.ElapsedTime)
    (called : same_elapsed elapsed expected = ok true) : elapsed = expected := by
  obtain ⟨returned, frames, actual, trace, bounded, equivalent⟩ := same_elapsed_spec elapsed expected
  have same : returned = true := by simpa only [Result.ok.injEq] using actual.symm.trans called
  exact equivalent.mp same

private theorem zero_denote (width : Std.Usize) : denote (reference.Register.ZERO width) = 0 := by
  unfold reference.Register.ZERO denote
  exact Tolerance.value_repeat_zero (N := width) width.val (le_refl _)

private theorem constructed_cut_time (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (bound : PolygonBound)
    (elapsed : reference.history.ElapsedTime) (admitted : PolygonCellGuard.Admitted bound)
    (constructed : PolygonConstruction.Constructed (PolygonConstructionAdmission.originalInput model slabs inherited) bound)
    (called : PolygonBound.elapsed bound = ok elapsed) :
    denote elapsed = PolygonConstruction.timePrefix (PolygonConstructionAdmission.originalInput model slabs inherited) slabs.val.length := by
  obtain ⟨actual, actual_call, actual_slot⟩ := bound_elapsed_spec bound admitted
  have same : actual = elapsed := by simpa only [Result.ok.injEq] using actual_call.symm.trans called
  rw [same] at actual_slot
  obtain ⟨history, frames, bound_same, chain, stored, exact_frames⟩ := constructed
  have nonempty : 1 ≤ slabs.val.length := by simpa only [bound_same, PolygonConstruction.boundOf, PolygonConstructionAdmission.originalInput] using admitted.nonempty
  rw [bound_same] at actual_slot
  change elapsed = PolygonConstruction.slot history.cuts (slabs.val.length - 1) at actual_slot
  have cut := stored.cuts (slabs.val.length - 1) (by change slabs.val.length - 1 < slabs.val.length; omega)
  have count : slabs.val.length - 1 + 1 = slabs.val.length := by omega
  rw [count] at cut
  exact (congrArg denote actual_slot).trans cut

theorem trace_success_meaning (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (trace : Trace self slabs polygon_budget guard_budget (.Ok interval) updated final) :
    ∃ capture model bound expected elapsed,
      SuccessMeaning self slabs polygon_budget updated guard_budget final interval capture model bound expected elapsed := by
  cases trace with
  | success capture model bound updated expected elapsed checked final operator polygon history elapsed_called compared manifest slabs_called =>
    obtain ⟨source_same, right_same, left_same, valid_model⟩ := operator_valid self capture model operator
    have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited
      polygon_budget updated bound valid_model.maximum polygon
    have constructed := PolygonConstruction.public_polygon_spec model slabs self.inherited polygon_budget valid_model (coherent_slabs self slabs admitted model)
    simp only [polygon, spec_ok, PolygonConstruction.EvaluationOutcome] at constructed
    obtain ⟨shape, paid, construction⟩ := constructed
    have elapsed_equal := compared_equal elapsed expected compared
    have history_meaning := HistoryDelay.elapsed_after_delay_spec reference.history.ElapsedTime.ZERO self.assessment.duration admitted.duration
    simp only [history, spec_ok] at history_meaning
    have duration : denote elapsed = Word.magnitude self.assessment.duration.bits := by
      rw [elapsed_equal, history_meaning.1, reference.history.ElapsedTime.ZERO, zero_denote, Nat.zero_add]
    have cut_time := constructed_cut_time model slabs self.inherited bound elapsed bound_admitted construction elapsed_called
    have entries := ManifestGuard.successful_all_original_entries self.manifest bound guard_budget final
      admitted.manifest.bounded bound_admitted manifest
    have custody := slabs_successful_custody bound 0#usize (Array.repeat 8#usize zeroSlab) checked bound_admitted slabs_called
    have padding := slabs_zero_padding bound checked bound_admitted slabs_called
    have bound_values : bound.source = model.source ∧ bound.slabs = slabs ∧ bound.inherited = self.inherited ∧
        bound.rates = Array.make 2#usize [self.assessment.audit.right_rate, self.assessment.audit.left_rate] := by
      obtain ⟨running, frames, same, chain, stored, exact_frames⟩ := construction
      rw [same]
      refine ⟨rfl, rfl, rfl, ?_⟩
      change Array.make 2#usize [model.right_rate.bits, model.left_rate.bits] = _
      rw [right_same, left_same, capture.right_retained, capture.left_retained, capture.right_bits, capture.left_bits]
    refine ⟨capture, model, bound, expected, elapsed, ?_⟩
    exact ⟨operator, polygon, valid_model, bound_admitted, construction, paid,
      bound_values.1, bound_values.2.1, bound_values.2.2.1, bound_values.2.2.2,
      history, elapsed_called, elapsed_equal, duration, cut_time.symm.trans duration,
      manifest, entries.1, entries.2.2,
      ⟨rfl, rfl, rfl, rfl, rfl, custody, padding.1, padding.2⟩⟩

theorem successful_receipt_semantics (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (interval : hybrid.reference_episode.guarded.GuardedInterval) (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Ok interval, updated, final)) :
    ∃ capture model bound expected elapsed,
      SuccessMeaning self slabs polygon_budget updated guard_budget final interval capture model bound expected elapsed :=
  trace_success_meaning self slabs polygon_budget updated guard_budget final interval admitted
    (actual_check_trace self slabs polygon_budget updated guard_budget final (.Ok interval) admitted called)

theorem actual_first_guard_refusal (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (entry : Std.Usize) (error : CellGuardError)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Guard entry error), updated, final)) :
    ∃ (capture : InputCapture self) (model : reference.transport.periodic.Periodic) (bound : PolygonBound),
      reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model) ∧
      Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated) ∧
      Manifest.check_bound self.manifest bound guard_budget = ok (.Err (.Guard entry error), final) ∧
      ManifestGuard.GuardStop self.manifest bound 0#usize guard_budget final entry error := by
  have trace := actual_check_trace self slabs polygon_budget updated guard_budget final (.Err (.Guard entry error)) admitted called
  cases trace with
  | guard capture model bound updated expected elapsed entry error final operator polygon history elapsed_called compared manifest =>
    have valid := (operator_valid self capture model operator).2.2.2
    have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited
      polygon_budget updated bound valid.maximum polygon
    exact ⟨capture, model, bound, operator, polygon, manifest,
      ManifestGuard.first_guard_refusal self.manifest bound guard_budget final entry error admitted.manifest.bounded bound_admitted manifest⟩

theorem actual_first_unresolved_entry_and_slab (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (entry slab : Std.Usize)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.Unresolved entry slab), updated, final)) :
    ∃ (capture : InputCapture self) (model : reference.transport.periodic.Periodic) (bound : PolygonBound),
      reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model) ∧
      Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated) ∧
      Manifest.check_bound self.manifest bound guard_budget = ok (.Err (.Unresolved entry slab), final) ∧
      ManifestGuard.UnresolvedStop self.manifest bound 0#usize guard_budget final entry slab := by
  have trace := actual_check_trace self slabs polygon_budget updated guard_budget final (.Err (.Unresolved entry slab)) admitted called
  cases trace with
  | unresolved capture model bound updated expected elapsed entry slab final operator polygon history elapsed_called compared manifest =>
    have valid := (operator_valid self capture model operator).2.2.2
    have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited
      polygon_budget updated bound valid.maximum polygon
    exact ⟨capture, model, bound, operator, polygon, manifest,
      ManifestGuard.first_unresolved_entry_and_slab self.manifest bound guard_budget final entry slab admitted.manifest.bounded bound_admitted manifest⟩

private theorem equal_value_digits (first last : List Std.U64) (count : Nat)
    (same : value first count = value last count) :
    ∀ index, index < count → first[index]!.val = last[index]!.val := by
  induction count with
  | zero => intro index inside; omega
  | succ count ih =>
    have digit : first[count]!.val = last[count]!.val := by
      rcases lt_trichotomy first[count]!.val last[count]!.val with smaller | equal | larger
      · have ordered := value_lt first last count smaller
        omega
      · exact equal
      · have ordered := value_lt last first count larger
        omega
    have before : value first count = value last count := (value_equal_digit first last count digit .eq).mp same
    intro index inside
    by_cases current : index = count
    · simpa only [current] using digit
    · exact ih before index (by omega)

private theorem denote_injective {width : Std.Usize} (first last : reference.Register width)
    (same : denote first = denote last) : first = last := by
  have digits := equal_value_digits first.limbs.val last.limbs.val width.val same
  have arrays : first.limbs = last.limbs := by
    apply Subtype.ext
    apply List.ext_getElem
    · rw [first.limbs.property, last.limbs.property]
    · intro index in_first in_last
      have inside : index < width.val := by simpa only [first.limbs.property] using in_first
      have digit := digits index inside
      simp only [getElem!_pos first.limbs.val index in_first, getElem!_pos last.limbs.val index in_last] at digit
      scalar_tac
  cases first; cases last
  cases arrays
  rfl

theorem same_elapsed_numerical_spec (first last : reference.history.ElapsedTime) :
    ∃ returned frames, same_elapsed first last = ok returned ∧ frames ≤ 35 ∧
      (returned = true ↔ denote first = denote last) := by
  obtain ⟨returned, frames, called, trace, bounded, equivalent⟩ := same_elapsed_spec first last
  exact ⟨returned, frames, called, bounded, equivalent.trans ⟨fun equal => congrArg denote equal, denote_injective first last⟩⟩

theorem actual_duration_mismatch (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (bits : Std.U64)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (.Err (.DurationMismatch bits), updated, final)) :
    bits = self.assessment.duration.bits ∧ final = guard_budget ∧
      ∃ (capture : InputCapture self) (model : reference.transport.periodic.Periodic) (bound : PolygonBound),
        reference.transport.periodic.Periodic.new capture.source capture.right capture.left = ok (.Ok model) ∧
        Periodic.polygon model slabs self.inherited polygon_budget = ok (.Ok bound, updated) ∧
        PolygonConstruction.Constructed (PolygonConstructionAdmission.originalInput model slabs self.inherited) bound ∧
        PolygonConstruction.timePrefix (PolygonConstructionAdmission.originalInput model slabs self.inherited)
          slabs.val.length ≠ Word.magnitude self.assessment.duration.bits := by
  have trace := actual_check_trace self slabs polygon_budget updated guard_budget final (.Err (.DurationMismatch bits)) admitted called
  cases trace with
  | mismatch capture model bound updated expected elapsed operator polygon history elapsed_called compared =>
    have valid := (operator_valid self capture model operator).2.2.2
    have bound_admitted := PolygonConstruction.public_successful_guard_admission model slabs self.inherited
      polygon_budget updated bound valid.maximum polygon
    have constructed := PolygonConstruction.public_polygon_spec model slabs self.inherited polygon_budget valid (coherent_slabs self slabs admitted model)
    simp only [polygon, spec_ok, PolygonConstruction.EvaluationOutcome] at constructed
    have time := constructed_cut_time model slabs self.inherited bound elapsed bound_admitted constructed.2.2 elapsed_called
    have expected_meaning := HistoryDelay.elapsed_after_delay_spec reference.history.ElapsedTime.ZERO self.assessment.duration admitted.duration
    simp only [history, spec_ok] at expected_meaning
    have expected_value : denote expected = Word.magnitude self.assessment.duration.bits := by
      rw [expected_meaning.1, reference.history.ElapsedTime.ZERO, zero_denote, Nat.zero_add]
    obtain ⟨comparison, frames, actual, bounded, equal⟩ := same_elapsed_numerical_spec elapsed expected
    have false_flag : comparison = false := by simpa only [Result.ok.injEq] using actual.symm.trans compared
    refine ⟨rfl, rfl, capture, model, bound, operator, polygon, constructed.2.2, ?_⟩
    intro same_time
    have true_flag := equal.mpr (time.trans (same_time.trans expected_value.symm))
    rw [false_flag] at true_flag
    cases true_flag

theorem actual_budget_accounting (self : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (admitted : Admitted self slabs)
    (called : IntervalSource.check_interval self slabs polygon_budget guard_budget = ok (returned, updated, final)) :
    PolygonAccounting polygon_budget updated returned ∧ (BeforeManifest returned → final = guard_budget) := by
  have trace := actual_check_trace self slabs polygon_budget updated guard_budget final returned admitted called
  exact ⟨trace_polygon_accounting self slabs polygon_budget updated guard_budget final returned trace,
    trace_guard_budget_before_manifest self slabs polygon_budget updated guard_budget final returned trace⟩

def stagedView (staged : StagedEpisodeDelay) (manifest : Manifest) : IntervalSource :=
  ⟨staged.prepared.assessment, staged.radius, staged.source, manifest⟩

abbrev StagedReturned := core.result.Result PreparedGuardedDelay GuardedDelayError

def liftedInterval (staged : StagedEpisodeDelay) : Returned → StagedReturned
  | .Ok interval => .Ok ⟨staged, interval⟩
  | .Err error => .Err error

/-- Only the six borrowed fields are returned through the owning loan continuation. -/
def restoredBorrowedFields (original supplied : StagedEpisodeDelay) : StagedEpisodeDelay :=
  { original with
    prepared := { original.prepared with prepared := { original.prepared.prepared with
      state := supplied.prepared.prepared.state, remaining := supplied.prepared.prepared.remaining } },
    radius := supplied.radius, elapsed := supplied.elapsed, ordinal := supplied.ordinal, packet := supplied.packet }

def BackwardTransport (staged : StagedEpisodeDelay) (returned : Returned)
    (back : StagedReturned → StagedEpisodeDelay) : Prop :=
  ∀ argument, back argument = match returned with
    | .Err _ => staged
    | .Ok _ => match argument with
      | .Err _ => staged
      | .Ok prepared => restoredBorrowedFields staged prepared.staged

private theorem factory_exact (staged : StagedEpisodeDelay) (manifest : Manifest) :
    IntervalSource.capture staged manifest = ok (stagedView staged manifest) := rfl

private theorem restored_original (staged : StagedEpisodeDelay) : restoredBorrowedFields staged staged = staged := by
  cases staged with
  | mk prepared radius elapsed ordinal packet next source snapshot =>
    cases prepared with
    | mk prepared assessment => cases prepared; rfl

/-!
The LLBC source guard separately retains the conditional generated Drop chain
PreparedGuardedDelay → StagedEpisodeDelay → PreparedAuditedDelay → PreparedDelay,
ending at candidate/acceptance UntrackedDestruct markers. Emitted Funs erases
those Drop actions. The following theorems establish its actual value and loan
continuation relation, without an allocator or native cancellation claim.
-/
theorem check_staged_follows_interval (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget) (returned : Returned)
    (called : IntervalSource.check_interval (stagedView staged manifest) slabs polygon_budget guard_budget = ok (returned, updated, final)) :
    ∃ back, PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget =
      ok (liftedInterval staged returned, back, updated, final) ∧
      BackwardTransport staged returned back ∧ back (liftedInterval staged returned) = staged := by
  cases returned with
  | Err error =>
    simp only [PreparedGuardedDelay.check_staged, factory_exact, called, bind_tc_ok]
    exact ⟨fun _ => staged, rfl, fun argument => rfl, rfl⟩
  | Ok interval =>
    simp only [PreparedGuardedDelay.check_staged, factory_exact, called, bind_tc_ok]
    refine ⟨_, rfl, ?_, ?_⟩
    · intro argument
      cases argument with
      | Err error => rfl
      | Ok prepared =>
        cases prepared with
        | mk supplied checked =>
          cases supplied with
          | mk supplied radius elapsed ordinal packet next source snapshot =>
            cases supplied with
            | mk supplied assessment => cases supplied; rfl
    · cases staged with
      | mk prepared radius elapsed ordinal packet next source snapshot =>
        cases prepared with
        | mk prepared assessment => cases prepared; rfl

theorem check_staged_spec (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget : PolygonBudget) (guard_budget : CellGuardBudget)
    (admitted : Admitted (stagedView staged manifest) slabs) :
    ∃ returned back updated final,
      PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (liftedInterval staged returned, back, updated, final) ∧
      IntervalSource.check_interval (stagedView staged manifest) slabs polygon_budget guard_budget = ok (returned, updated, final) ∧
      Trace (stagedView staged manifest) slabs polygon_budget guard_budget returned updated final ∧
      BackwardTransport staged returned back ∧ back (liftedInterval staged returned) = staged := by
  obtain ⟨returned, updated, final, called, trace⟩ := check_interval_spec (stagedView staged manifest) slabs polygon_budget guard_budget admitted
  obtain ⟨back, owning_call, transport, restored⟩ := check_staged_follows_interval staged manifest slabs polygon_budget updated guard_budget final returned called
  exact ⟨returned, back, updated, final, owning_call, called, trace, transport, restored⟩

theorem successful_staged_constructor (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (called : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final)) :
    prepared.staged = staged ∧ back (.Ok prepared) = staged ∧
      ∃ capture model bound expected elapsed,
        SuccessMeaning (stagedView staged manifest) slabs polygon_budget updated guard_budget final prepared.interval capture model bound expected elapsed := by
  obtain ⟨returned, actual_back, after_polygon, after_guard, actual_call, interval_call, trace, transport, restored⟩ :=
    check_staged_spec staged manifest slabs polygon_budget guard_budget admitted
  have identities : liftedInterval staged returned = .Ok prepared ∧ actual_back = back ∧ after_polygon = updated ∧ after_guard = final := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual_call.symm.trans called
  rcases identities with ⟨same, rfl, rfl, rfl⟩
  cases returned with
  | Err error => simp only [liftedInterval, reduceCtorEq] at same
  | Ok interval =>
    have prepared_same : ⟨staged, interval⟩ = prepared := by simpa only [liftedInterval, core.result.Result.Ok.injEq] using same
    rw [← prepared_same]
    exact ⟨rfl, restored, successful_receipt_semantics (stagedView staged manifest) slabs polygon_budget _ guard_budget _ interval admitted interval_call⟩

theorem successful_staged_backward_transport (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (called : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final)) :
    ∀ argument, back argument = match argument with
      | .Err _ => staged
      | .Ok supplied => restoredBorrowedFields staged supplied.staged := by
  obtain ⟨returned, actual_back, after_polygon, after_guard, actual_call, interval_call, trace, transport, restored⟩ :=
    check_staged_spec staged manifest slabs polygon_budget guard_budget admitted
  have identities : liftedInterval staged returned = .Ok prepared ∧ actual_back = back ∧ after_polygon = updated ∧ after_guard = final := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual_call.symm.trans called
  rcases identities with ⟨same, rfl, rfl, rfl⟩
  cases returned with
  | Err error => simp only [liftedInterval, reduceCtorEq] at same
  | Ok interval => exact transport

def committedStaged (staged : StagedEpisodeDelay) (remaining : Std.U64) : StagedEpisodeDelay :=
  { staged with
    prepared := { staged.prepared with prepared := { staged.prepared.prepared with
      state := staged.prepared.prepared.candidate, remaining } },
    radius := staged.next.radius, elapsed := staged.next.elapsed,
    ordinal := staged.next.ordinal, packet := staged.next.packet }

def committedDelay (staged : StagedEpisodeDelay) : EpisodeDelay :=
  ⟨staged.prepared.prepared.state, staged.prepared.prepared.acceptance,
    staged.prepared.assessment, staged.snapshot⟩

def committedPrepared (prepared : PreparedGuardedDelay) (remaining : Std.U64) : PreparedGuardedDelay :=
  ⟨committedStaged prepared.staged remaining, prepared.interval⟩

def committedReceipt (prepared : PreparedGuardedDelay) : GuardedEpisodeDelay :=
  ⟨committedDelay prepared.staged, prepared.interval⟩

/-- This value premise belongs to the staged ledger, not to interval checking. -/
structure NextSnapshotCoherent (staged : StagedEpisodeDelay) : Prop where
  radius : staged.next.radius = staged.snapshot.radius
  elapsed : staged.next.elapsed = staged.snapshot.elapsed
  ordinal : staged.next.ordinal = staged.snapshot.ordinal
  packet : staged.next.packet = staged.snapshot.status

private theorem prepared_commit_spec {X Report : Type} (prepared : hybrid.PreparedDelay X Report)
    (positive : 0 < prepared.remaining.val) :
    ∃ remaining, hybrid.PreparedDelay.commit prepared =
      ok ((prepared.state, prepared.acceptance), { prepared with state := prepared.candidate, remaining }) ∧
      remaining.val + 1 = prepared.remaining.val := by
  obtain ⟨remaining, decremented, arithmetic⟩ := spec_imp_exists
    (Std.U64.sub_spec (x := prepared.remaining) (y := 1#u64) (by scalar_tac))
  refine ⟨remaining, ?_, by scalar_tac⟩
  simp only [hybrid.PreparedDelay.commit, core.mem.replace, decremented, bind_tc_ok]
  rfl

/-- The emitted post-stage commit installs the retained candidate and spends one allowance. -/
theorem guarded_commit_spec (prepared : PreparedGuardedDelay)
    (positive : 0 < prepared.staged.prepared.prepared.remaining.val) :
    ∃ remaining, PreparedGuardedDelay.commit prepared =
      ok (committedReceipt prepared, committedPrepared prepared remaining) ∧
      remaining.val + 1 = prepared.staged.prepared.prepared.remaining.val := by
  obtain ⟨remaining, called, paid⟩ := prepared_commit_spec prepared.staged.prepared.prepared positive
  refine ⟨remaining, ?_, paid⟩
  simp only [PreparedGuardedDelay.commit, StagedEpisodeDelay.commit,
    hybrid.endpoint.PreparedAuditedDelay.commit, called, bind_tc_ok]
  rfl

/-- Zero allowance is an emitted arithmetic failure, outside positive-allowance admission. -/
theorem guarded_commit_classification (prepared : PreparedGuardedDelay) :
    if prepared.staged.prepared.prepared.remaining = 0#u64 then
      PreparedGuardedDelay.commit prepared = fail .integerOverflow
    else ∃ remaining, PreparedGuardedDelay.commit prepared =
      ok (committedReceipt prepared, committedPrepared prepared remaining) ∧
      remaining.val + 1 = prepared.staged.prepared.prepared.remaining.val := by
  by_cases empty : prepared.staged.prepared.prepared.remaining = 0#u64
  · rw [if_pos empty]
    have underflow : prepared.staged.prepared.prepared.remaining - 1#u64 = fail .integerOverflow := by
      rw [empty]
      rfl
    simp only [PreparedGuardedDelay.commit, StagedEpisodeDelay.commit,
      hybrid.endpoint.PreparedAuditedDelay.commit, hybrid.PreparedDelay.commit, core.mem.replace]
    rw [underflow]
    rfl
  · rw [if_neg empty]
    exact guarded_commit_spec prepared (by scalar_tac)

theorem actual_commit_custody (prepared updated : PreparedGuardedDelay) (delay : GuardedEpisodeDelay)
    (positive : 0 < prepared.staged.prepared.prepared.remaining.val)
    (called : PreparedGuardedDelay.commit prepared = ok (delay, updated)) :
    ∃ remaining, delay = committedReceipt prepared ∧ updated = committedPrepared prepared remaining ∧
      remaining.val + 1 = prepared.staged.prepared.prepared.remaining.val := by
  obtain ⟨remaining, actual, paid⟩ := guarded_commit_spec prepared positive
  have same : committedReceipt prepared = delay ∧ committedPrepared prepared remaining = updated := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual.symm.trans called
  exact ⟨remaining, same.1.symm, same.2.symm, paid⟩

theorem coherent_commit_ledger (prepared updated : PreparedGuardedDelay) (delay : GuardedEpisodeDelay)
    (positive : 0 < prepared.staged.prepared.prepared.remaining.val)
    (coherent : NextSnapshotCoherent prepared.staged)
    (called : PreparedGuardedDelay.commit prepared = ok (delay, updated)) :
    updated.staged.radius = prepared.staged.snapshot.radius ∧
      updated.staged.elapsed = prepared.staged.snapshot.elapsed ∧
      updated.staged.ordinal = prepared.staged.snapshot.ordinal ∧
      updated.staged.packet = prepared.staged.snapshot.status ∧
      delay.delay.snapshot = prepared.staged.snapshot := by
  obtain ⟨remaining, rfl, rfl, paid⟩ := actual_commit_custody prepared updated delay positive called
  exact ⟨coherent.radius, coherent.elapsed, coherent.ordinal, coherent.packet, rfl⟩

private theorem restored_committed (staged : StagedEpisodeDelay) (remaining : Std.U64) :
    restoredBorrowedFields staged (committedStaged staged remaining) = committedStaged staged remaining := by
  cases staged with
  | mk prepared radius elapsed ordinal packet next source snapshot =>
    cases prepared with
    | mk prepared assessment => cases prepared; rfl

/-- Checking and committing forward the same staged value, interval and borrowed-field continuation. -/
theorem checked_commit_preserves_certified_interval (staged : StagedEpisodeDelay) (manifest : Manifest) (slabs : Slice PolygonSlab)
    (polygon_budget updated : PolygonBudget) (guard_budget final : CellGuardBudget)
    (prepared : PreparedGuardedDelay) (back : StagedReturned → StagedEpisodeDelay)
    (admitted : Admitted (stagedView staged manifest) slabs)
    (positive : 0 < staged.prepared.prepared.remaining.val)
    (called : PreparedGuardedDelay.check_staged staged manifest slabs polygon_budget guard_budget = ok (.Ok prepared, back, updated, final)) :
    ∃ remaining,
      PreparedGuardedDelay.commit prepared = ok (committedReceipt prepared, committedPrepared prepared remaining) ∧
      prepared.staged = staged ∧ remaining.val + 1 = staged.prepared.prepared.remaining.val ∧
      back (.Ok (committedPrepared prepared remaining)) = committedStaged staged remaining ∧
      ∃ capture model bound expected elapsed,
        SuccessMeaning (stagedView staged manifest) slabs polygon_budget updated guard_budget final prepared.interval capture model bound expected elapsed := by
  obtain ⟨same_staged, restored, meaning⟩ := successful_staged_constructor staged manifest slabs polygon_budget updated guard_budget final prepared back admitted called
  obtain ⟨remaining, committed, paid⟩ := guarded_commit_spec prepared (by simpa only [same_staged] using positive)
  have transport := successful_staged_backward_transport staged manifest slabs polygon_budget updated guard_budget final prepared back admitted called
  refine ⟨remaining, committed, same_staged, by simpa only [same_staged] using paid, ?_, meaning⟩
  rw [transport]
  simp only [committedPrepared, same_staged, restored_committed]

end Navier.SourceProofs.Arithmetic.GuardedInterval

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.audit_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.audit_words_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.input_capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.input_capture_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_check_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_check_trace

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.check_interval_no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.trace_guard_budget_before_manifest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.trace_guard_budget_before_manifest

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.trace_polygon_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.trace_polygon_accounting

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.captured_original_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.captured_original_words

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.trace_success_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.trace_success_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.successful_receipt_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.successful_receipt_semantics

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_first_guard_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_first_guard_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_first_unresolved_entry_and_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_first_unresolved_entry_and_slab

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.same_elapsed_numerical_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.same_elapsed_numerical_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_duration_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_duration_mismatch

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_budget_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_budget_accounting

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.check_staged_follows_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.check_staged_follows_interval

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.check_staged_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.check_staged_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.successful_staged_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.successful_staged_constructor

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.successful_staged_backward_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.successful_staged_backward_transport

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.guarded_commit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.guarded_commit_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.guarded_commit_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.guarded_commit_classification

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.actual_commit_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.actual_commit_custody

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.coherent_commit_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.coherent_commit_ledger

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedInterval.checked_commit_preserves_certified_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedInterval.checked_commit_preserves_certified_interval
