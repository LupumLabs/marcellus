import Navier.Verification.GuardedRunReplacementTotality

/-! Typed slab inputs retain actual constructor and decoder provenance. -/
namespace Navier.Verification.GuardedRunSlabInputs

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open reference.operations reference.transport.periodic.audit.polygon
open Navier.SourceProofs.Arithmetic
open GuardedInterval (analysisAt)
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem constructor_returns (duration : reference.duration.Duration) (endpoint : Slice FiniteBinary64) :
    ∃ slab, NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      duration endpoint = ok slab ∧ slab.duration = duration ∧ slab.endpoint = endpoint :=
  ⟨⟨duration, endpoint⟩, rfl, rfl, rfl⟩

theorem constructor_retains (duration : reference.duration.Duration) (endpoint : Slice FiniteBinary64)
    (slab : PolygonSlab)
    (actual : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      duration endpoint = ok slab) :
    slab.duration = duration ∧ slab.endpoint = endpoint := by
  have retained : ({ duration, endpoint } : PolygonSlab) = slab := Result.ok.inj actual
  cases retained
  exact ⟨rfl, rfl⟩

/-- The constructor preserves input validity without performing validation. -/
theorem constructor_valid (duration : reference.duration.Duration) (endpoint : Slice FiniteBinary64)
    (slab : PolygonSlab)
    (actual : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      duration endpoint = ok slab)
    (time_valid : Duration.Valid duration) (values_valid : PeriodicReference.ValidValues endpoint.val) :
    PeriodicReference.ValidValues slab.endpoint.val ∧ Duration.Valid slab.duration := by
  obtain ⟨same_time, same_endpoint⟩ := constructor_retains duration endpoint slab actual
  exact ⟨by rw [same_endpoint]; exact values_valid, by rw [same_time]; exact time_valid⟩

theorem duration_from_actual_decode (word : Std.U64) (duration : reference.duration.Duration)
    (actual : NavierArithmeticSource.reference.duration.Duration.from_bits word = ok (.Ok duration)) :
    duration.bits = word ∧ Duration.Valid duration := by
  have classified := Duration.from_bits_spec word
  simpa only [actual, spec_ok] using classified

/-- Each returned operand retains its own source word, including signed zero. -/
theorem endpoint_from_actual_decodes (words : Slice Std.U64) (endpoint : Slice FiniteBinary64)
    (same_length : endpoint.val.length = words.val.length)
    (decoded : ∀ index (inside : index < endpoint.val.length),
      NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
        (words.val[index]'(by omega)) = ok (some (endpoint.val[index]'inside))) :
    PeriodicReference.ValidValues endpoint.val ∧
      ∀ index (inside : index < endpoint.val.length),
        (endpoint.val[index]'inside).bits = words.val[index]'(by omega) := by
  have each (index : Nat) (inside : index < endpoint.val.length) :
      (endpoint.val[index]'inside).bits = words.val[index]'(by omega) ∧
        FiniteOperand.Valid (endpoint.val[index]'inside) := by
    have classified := FiniteOperand.from_bits_spec (words.val[index]'(by omega))
    simpa only [decoded index inside, spec_ok] using classified
  exact ⟨fun index inside => (each index inside).2, fun index inside => (each index inside).1⟩

theorem constructor_from_actual_decodes (word : Std.U64) (duration : reference.duration.Duration)
    (words : Slice Std.U64) (endpoint : Slice FiniteBinary64) (slab : PolygonSlab)
    (time_decoded : NavierArithmeticSource.reference.duration.Duration.from_bits word = ok (.Ok duration))
    (same_length : endpoint.val.length = words.val.length)
    (values_decoded : ∀ index (inside : index < endpoint.val.length),
      NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
        (words.val[index]'(by omega)) = ok (some (endpoint.val[index]'inside)))
    (constructed : NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
      duration endpoint = ok slab) :
    slab.duration = duration ∧ slab.endpoint = endpoint ∧ slab.duration.bits = word ∧
      PeriodicReference.ValidValues slab.endpoint.val ∧ Duration.Valid slab.duration := by
  obtain ⟨bits, time_valid⟩ := duration_from_actual_decode word duration time_decoded
  obtain ⟨values_valid, retained_words⟩ := endpoint_from_actual_decodes words endpoint same_length values_decoded
  obtain ⟨same_time, same_endpoint⟩ := constructor_retains duration endpoint slab constructed
  obtain ⟨values_valid, time_valid⟩ := constructor_valid duration endpoint slab constructed time_valid values_valid
  exact ⟨same_time, same_endpoint, by rw [same_time]; exact bits, values_valid, time_valid⟩

/-- Pointwise actual construction is sufficient at every finite slice length. -/
theorem slice_valid_of_actual_constructors (slabs : Slice PolygonSlab)
    (constructed : ∀ index (inside : index < slabs.val.length),
      ∃ duration endpoint,
        NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
          duration endpoint = ok (slabs.val[index]'inside) ∧
        Duration.Valid duration ∧ PeriodicReference.ValidValues endpoint.val) :
    SlabsValid slabs := by
  intro index inside
  obtain ⟨duration, endpoint, actual, time_valid, values_valid⟩ := constructed index inside
  have valid := constructor_valid duration endpoint (slabs.val[index]'inside) actual time_valid values_valid
  simpa only [GuardedInterval.analysisAt, PolygonConstructionAdmission.slabAt,
    List.getElem?_eq_getElem inside, Option.getD_some] using valid

theorem slice_valid_of_actual_decodes (slabs : Slice PolygonSlab)
    (constructed : ∀ index (inside : index < slabs.val.length),
      ∃ (word : Std.U64) (duration : reference.duration.Duration)
        (words : Slice Std.U64) (endpoint : Slice FiniteBinary64),
        NavierArithmeticSource.reference.duration.Duration.from_bits word = ok (.Ok duration) ∧
        ∃ same_length : endpoint.val.length = words.val.length,
        (∀ cell (active : cell < endpoint.val.length),
          NavierArithmeticSource.reference.operations.FiniteBinary64.from_bits
            (words.val[cell]'(by omega)) = ok (some (endpoint.val[cell]'active))) ∧
        NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
          duration endpoint = ok (slabs.val[index]'inside)) :
    SlabsValid slabs := by
  apply slice_valid_of_actual_constructors slabs
  intro index inside
  obtain ⟨word, duration, words, endpoint, time_decoded, same_length, values_decoded, actual⟩ :=
    constructed index inside
  have time_valid := (duration_from_actual_decode word duration time_decoded).2
  have values_valid := (endpoint_from_actual_decodes words endpoint same_length values_decoded).1
  exact ⟨duration, endpoint, actual, time_valid, values_valid⟩

end Navier.Verification.GuardedRunSlabInputs

/-- info: 'Navier.Verification.GuardedRunSlabInputs.constructor_returns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.constructor_returns

/-- info: 'Navier.Verification.GuardedRunSlabInputs.constructor_retains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.constructor_retains

/-- info: 'Navier.Verification.GuardedRunSlabInputs.constructor_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.constructor_valid

/-- info: 'Navier.Verification.GuardedRunSlabInputs.duration_from_actual_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.duration_from_actual_decode

/-- info: 'Navier.Verification.GuardedRunSlabInputs.endpoint_from_actual_decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.endpoint_from_actual_decodes

/-- info: 'Navier.Verification.GuardedRunSlabInputs.constructor_from_actual_decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.constructor_from_actual_decodes

/-- info: 'Navier.Verification.GuardedRunSlabInputs.slice_valid_of_actual_constructors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.slice_valid_of_actual_constructors

/-- info: 'Navier.Verification.GuardedRunSlabInputs.slice_valid_of_actual_decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunSlabInputs.slice_valid_of_actual_decodes
