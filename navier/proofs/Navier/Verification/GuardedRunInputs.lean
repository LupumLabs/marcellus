import Navier.Verification.EpisodeEndpoint
import Navier.Verification.OwnedAnalysis

/-! Safe replacement inputs derived from the actual accepted stage call. -/
namespace Navier.Verification.GuardedRunInputs

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.operations reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView)
open Navier.Verification.EpisodeProducer

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

/-- Only assessed word validity is needed before polygon or manifest work. -/
theorem input_capture_of_audit_fields (view : IntervalSource)
    (bounded : view.assessment.audit.cells.val ≤ 64)
    (source_finite : ∀ index, index < view.assessment.audit.cells.val →
      Word.exponent (GuardedIntervalCapture.arrayAt view.assessment.audit.source 0#u64 index) < 2047)
    (right_finite : Word.exponent view.assessment.audit.right_rate < 2047)
    (left_finite : Word.exponent view.assessment.audit.left_rate < 2047) :
    Nonempty (InputCapture view) := by
  obtain ⟨words, observed, source_values, source_length, _, _, right_bits, left_bits⟩ :=
    GuardedInterval.audit_words_spec view.assessment.audit bounded
  have finite : GuardedIntervalCapture.FiniteWords words.source := by
    intro index inside
    have active : index < view.assessment.audit.cells.val := by omega
    have original : GuardedIntervalCapture.wordAt words.source index =
        GuardedIntervalCapture.arrayAt view.assessment.audit.source 0#u64 index := by
      simp only [GuardedIntervalCapture.wordAt, source_values,
        List.getElem?_take_of_lt active, GuardedIntervalCapture.arrayAt]
    change Word.exponent (GuardedIntervalCapture.wordAt words.source index) < 2047
    rw [original]
    exact source_finite index active
  obtain ⟨buffer, _, copied_call, _, _, _⟩ :=
    GuardedIntervalCapture.capture_source_spec words.source 0#usize
      (Array.repeat 64#usize NavierArithmeticSource.reference.operations.FiniteBinary64.ZERO)
      (by omega) finite
  obtain ⟨right, right_call, _, _⟩ := FiniteOperand.admitted words.right_rate
    (by rw [right_bits]; exact right_finite)
  obtain ⟨left, left_call, _, _⟩ := FiniteOperand.admitted words.left_rate
    (by rw [left_bits]; exact left_finite)
  have capacity : words.source.val.length ≤ 64 := by omega
  obtain ⟨source, range_call, _, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨Slice.len words.source⟩ buffer.to_slice (by scalar_tac))
  have sliced : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64)) buffer
      ⟨Slice.len words.source⟩ = ok source := by
    rw [Array.index_SliceIndexRangeToUsizeSlice]
    exact range_call
  have producer_words : reference.transport.periodic.audit.Audit.words view.assessment.audit = ok words := by
    rw [Navier.Verification.OwnedAnalysis.words_agrees]
    exact observed
  have producer_copy : capture_source_from words.source 0#usize
      (Array.repeat 64#usize FiniteBinary64.ZERO) = ok buffer := by
    rw [Navier.Verification.OwnedAnalysis.source_copy_agrees,
      Navier.Verification.OwnedAnalysis.zero_operand_agrees]
    exact copied_call
  have producer_right : FiniteBinary64.from_bits words.right_rate = ok (some right) := by
    rw [Navier.Verification.OwnedAnalysis.decode_agrees]
    exact right_call
  have producer_left : FiniteBinary64.from_bits words.left_rate = ok (some left) := by
    rw [Navier.Verification.OwnedAnalysis.decode_agrees]
    exact left_call
  obtain ⟨capture, _, _, _, _, _⟩ := Navier.Verification.OwnedAnalysis.input_capture_returned
    view words buffer right left source producer_words producer_copy producer_right producer_left sliced
  exact ⟨capture⟩

/-- The prior stage supplies word admission and duration validity without a limit origin. -/
theorem produced_words_and_duration [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    ∃ words : NavierArithmeticSource.reference.rhs.Words,
      RhsAudit.InputAdmitted words ∧
      NavierArithmeticSource.reference.transport.periodic.audit.Audit.words
        staged.prepared.assessment.audit = ok words ∧
      Duration.Valid staged.prepared.assessment.duration := by
  obtain ⟨word, duration, decoded, duration_same, _, assessed⟩ :=
    Navier.Verification.EpisodeEndpoint.produced_assessment owner target limit rhs afterRhs
      endpoint afterEndpoint staged back actual
  obtain ⟨acquired⟩ := EndpointAcquisition.returned _ _ _ _ _ _ _ _ _ _ assessed
  have arithmetic_called := acquired.called
  rw [EndpointCapture.assessment_shared] at arithmetic_called
  obtain ⟨execution⟩ := OwnedEndpoint.returned _ _ _ _ _ _ _ _ _ arithmetic_called
  obtain ⟨admitted, _, _, observed, _⟩ := PeriodicAudit.successful_distance
    acquired.model acquired.valid rhs execution.intermediate execution.rounded execution.assembled
  have report_words : NavierArithmeticSource.reference.transport.periodic.audit.Audit.words
      staged.prepared.assessment.audit =
      ok (PeriodicAudit.inputWords acquired.model execution.rounded.values) := by
    have audit_same : staged.prepared.assessment.audit = execution.rounded.audit :=
      congrArg (fun (report : NavierArithmeticSource.reference.transport.periodic.audit.endpoint.EndpointReport) =>
        report.audit) execution.report_eq
    exact (congrArg NavierArithmeticSource.reference.transport.periodic.audit.Audit.words audit_same).trans observed
  have checked := Duration.from_bits_spec word
  simp only [decoded, spec_ok] at checked
  refine ⟨PeriodicAudit.inputWords acquired.model execution.rounded.values,
    admitted, report_words, ?_⟩
  rw [duration_same]
  exact checked.2

theorem produced_input_capture [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner) (manifest : Manifest)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    Nonempty (InputCapture (stagedView staged manifest)) := by
  obtain ⟨words, admitted, observed, _⟩ := produced_words_and_duration owner target limit
    rhs afterRhs endpoint afterEndpoint staged back actual
  have producer_words : reference.transport.periodic.audit.Audit.words
      staged.prepared.assessment.audit = ok words := by
    rw [Navier.Verification.OwnedAnalysis.words_agrees]
    exact observed
  obtain ⟨bounded, source_values, source_length, right_bits, left_bits⟩ :=
    Navier.Verification.OwnedAnalysis.audit_words_returned staged.prepared.assessment.audit words producer_words
  apply input_capture_of_audit_fields (stagedView staged manifest)
  · exact bounded
  · intro index inside
    change index < staged.prepared.assessment.audit.cells.val at inside
    have active : index < words.source.val.length := by omega
    have original : (words.source.val[index]?).getD 0#u64 =
        GuardedIntervalCapture.arrayAt staged.prepared.assessment.audit.source 0#u64 index := by
      simp only [source_values, List.getElem?_take_of_lt inside, GuardedIntervalCapture.arrayAt]
    have finite : Word.exponent ((words.source.val[index]?).getD 0#u64) < 2047 := by
      simpa only [List.getElem?_eq_getElem active, Option.getD_some,
        getElem!_pos words.source.val index active] using (admitted.fields index active).1
    rw [original] at finite
    exact finite
  · change Word.exponent staged.prepared.assessment.audit.right_rate < 2047
    rw [← right_bits]
    exact admitted.right.1
  · change Word.exponent staged.prepared.assessment.audit.left_rate < 2047
    rw [← left_bits]
    exact admitted.left.1

theorem produced_duration_valid [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
    (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner)
    (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, back, afterRhs, afterEndpoint)) :
    Duration.Valid staged.prepared.assessment.duration := by
  obtain ⟨_, _, _, valid⟩ := produced_words_and_duration owner target limit rhs afterRhs
    endpoint afterEndpoint staged back actual
  exact valid

end Navier.Verification.GuardedRunInputs

/-- info: 'Navier.Verification.GuardedRunInputs.input_capture_of_audit_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputs.input_capture_of_audit_fields
/-- info: 'Navier.Verification.GuardedRunInputs.produced_words_and_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputs.produced_words_and_duration
/-- info: 'Navier.Verification.GuardedRunInputs.produced_input_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputs.produced_input_capture
/-- info: 'Navier.Verification.GuardedRunInputs.produced_duration_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputs.produced_duration_valid
