import Navier.Verification.GuardedRunSlabInputs
import Navier.Verification.GuardedRunReplacementTotalityRegressions

namespace Navier.Verification.GuardedRunSlabInputsRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid.reference_episode.guarded
open reference.operations reference.transport.periodic.audit.polygon
open Navier.SourceProofs.Arithmetic
open GuardedInterval (InputCapture analysisAt)
open Navier.Verification.GuardedRunSlabInputs
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem actual_constructor_identity (duration : reference.duration.Duration) (endpoint : Slice FiniteBinary64) :
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new duration endpoint =
      ok ({ duration, endpoint } : PolygonSlab) := rfl

theorem actual_decoded_zero_duration (duration : reference.duration.Duration)
    (decoded : NavierArithmeticSource.reference.duration.Duration.from_bits 0#u64 = ok (.Ok duration))
    (endpoint : Slice FiniteBinary64) (valid : PeriodicReference.ValidValues endpoint.val)
    (slab : PolygonSlab)
    (constructed : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      duration endpoint = ok slab) :
    slab.duration.bits = 0#u64 ∧ PeriodicReference.ValidValues slab.endpoint.val ∧ Duration.Valid slab.duration := by
  obtain ⟨bits, time_valid⟩ := duration_from_actual_decode 0#u64 duration decoded
  obtain ⟨values_valid, time_valid⟩ := constructor_valid duration endpoint slab constructed time_valid valid
  have same := (constructor_retains duration endpoint slab constructed).1
  exact ⟨by rw [same]; exact bits, values_valid, time_valid⟩

theorem actual_endpoint_decode (word : Std.U64) (operand : FiniteBinary64)
    (decoded : NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits word = ok (some operand)) :
    operand.bits = word ∧ FiniteOperand.Valid operand := by
  obtain ⟨same, valid⟩ := FiniteOperand.admitted_round_trip word operand decoded
  have bits : operand.bits = word := Result.ok.inj same
  exact ⟨bits, valid⟩

theorem actual_empty_slice (slabs : Slice PolygonSlab) (empty : slabs.val = []) : SlabsValid slabs := by
  intro index inside
  simp only [empty, List.length_nil, Nat.not_lt_zero] at inside

section Refusal

variable (view : IntervalSource) (input : InputCapture view)
variable (duration : Duration.Valid view.assessment.duration)
variable (slabs : Slice PolygonSlab) (polygon : PolygonBudget) (capture : PolygonCaptureBudget)
variable (constructed : ∀ index (inside : index < slabs.val.length),
  ∃ time endpoint,
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      time endpoint = ok (slabs.val[index]'inside) ∧
    Duration.Valid time ∧ PeriodicReference.ValidValues endpoint.val)
include input duration constructed

theorem actual_excess_count_refuses (too_many : 8 < slabs.val.length) :
    ∃ error updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (.Err error, updated, final) := by
  exact Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_count
    view slabs polygon capture input duration (slice_valid_of_actual_constructors slabs constructed) (Or.inr too_many)

theorem actual_wrong_dimensions_refuses (index : Nat) (inside : index < slabs.val.length)
    (mismatch : (analysisAt slabs index).endpoint.val.length ≠ input.source.val.length) :
    ∃ error updated final,
      IntervalSource.check_owned_analysis view slabs polygon capture = ok (.Err error, updated, final) := by
  exact Navier.Verification.GuardedRunReplacementTotalityRegressions.actual_bad_dimensions
    view slabs polygon capture input duration (slice_valid_of_actual_constructors slabs constructed) index inside mismatch

end Refusal

end Navier.Verification.GuardedRunSlabInputsRegressions

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_constructor_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_constructor_identity

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_decoded_zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_decoded_zero_duration

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_endpoint_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_endpoint_decode

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_empty_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_empty_slice

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_excess_count_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_excess_count_refuses

/-- info: 'Navier.Verification.GuardedRunSlabInputsRegressions.actual_wrong_dimensions_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputsRegressions.actual_wrong_dimensions_refuses
