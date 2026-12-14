import Navier.Verification.GuardedRunInputs

namespace Navier.Verification.GuardedRunInputsRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.affine.time.endpoint
open reference.transport.periodic.audit.affine.time.endpoint.limit
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture stagedView)
open Navier.Verification.EpisodeProducer
open Navier.Verification.GuardedRunInputs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]
variable (owner : EpisodeDelayOwner) (target : F64) (limit : EndpointLimit)
variable (rhs afterRhs : reference.rhs.AuditBudget) (endpoint afterEndpoint : EndpointBudget)
variable (staged : StagedEpisodeDelay) (back : StageReturned → EpisodeDelayOwner) (manifest : Manifest)
variable (actual : EpisodeDelayOwner.stage owner target limit rhs endpoint =
  ok (.Ok staged, back, afterRhs, afterEndpoint))

include actual

theorem actual_source_capacity :
    ∃ capture : InputCapture (stagedView staged manifest), capture.source.val.length ≤ 64 := by
  obtain ⟨capture⟩ := produced_input_capture owner target limit rhs afterRhs endpoint afterEndpoint
    staged back manifest actual
  obtain ⟨words, admitted, observed, _⟩ := produced_words_and_duration owner target limit rhs afterRhs
    endpoint afterEndpoint staged back actual
  change NavierArithmeticSource.reference.transport.periodic.audit.Audit.words
    (stagedView staged manifest).assessment.audit = ok words at observed
  rw [capture.words_called] at observed
  have same : capture.words = words := by simpa only [Result.ok.injEq] using observed
  refine ⟨capture, ?_⟩
  rw [capture.source_length, same]
  exact admitted.maximum

theorem actual_rates_decode :
    ∃ capture : InputCapture (stagedView staged manifest),
      NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
        staged.prepared.assessment.audit.right_rate = ok (some capture.right) ∧
      NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
        staged.prepared.assessment.audit.left_rate = ok (some capture.left) := by
  obtain ⟨capture⟩ := produced_input_capture owner target limit rhs afterRhs endpoint afterEndpoint
    staged back manifest actual
  refine ⟨capture, ?_, ?_⟩
  · change NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
      (stagedView staged manifest).assessment.audit.right_rate = ok (some capture.right)
    rw [← capture.right_bits]
    exact capture.right_called
  · change NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
      (stagedView staged manifest).assessment.audit.left_rate = ok (some capture.left)
    rw [← capture.left_bits]
    exact capture.left_called

theorem actual_duration_roundtrip :
    NavierArithmeticSource.reference.duration.Duration.from_bits
      staged.prepared.assessment.duration.bits = ok (.Ok staged.prepared.assessment.duration) ∧
      Duration.Valid staged.prepared.assessment.duration := by
  obtain ⟨word, duration, decoded, same, _, _⟩ :=
    Navier.Verification.EpisodeEndpoint.produced_assessment owner target limit rhs afterRhs
      endpoint afterEndpoint staged back actual
  have checked := Duration.from_bits_spec word
  simp only [decoded, WP.spec_ok] at checked
  rw [same, checked.1]
  exact ⟨decoded, checked.2⟩

end Navier.Verification.GuardedRunInputsRegressions

/-- info: 'Navier.Verification.GuardedRunInputsRegressions.actual_source_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputsRegressions.actual_source_capacity
/-- info: 'Navier.Verification.GuardedRunInputsRegressions.actual_rates_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputsRegressions.actual_rates_decode
/-- info: 'Navier.Verification.GuardedRunInputsRegressions.actual_duration_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunInputsRegressions.actual_duration_roundtrip
