import Navier.Arithmetic.PolygonConstruction

/-! Decoder and constructor origins supply the private slab representation invariant.
Successful polygon checking alone does not establish these origins after erasure.
-/

namespace Navier.SourceProofs.Arithmetic.PolygonRepresentation

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport.periodic.audit.polygon

set_option autoImplicit false

/-- Every retained endpoint operand is an actual successful finite-word decode. -/
def DecodedValues (values : List FiniteBinary64) : Prop :=
  ∀ index, (inside : index < values.length) →
    ∃ word, FiniteBinary64.from_bits word = ok (some values[index])

theorem decoded_values_valid (values : List FiniteBinary64) (origin : DecodedValues values) :
    PeriodicReference.ValidValues values := by
  intro index inside
  obtain ⟨word, called⟩ := origin index inside
  have checked := FiniteOperand.from_bits_spec word
  simp only [called, spec_ok] at checked
  exact checked.2

/-- Duration and endpoints precede the actual immutable slab constructor. -/
def SlabOrigin (slab : PolygonSlab) : Prop :=
  ∃ (word : Std.U64) (duration : reference.duration.Duration)
      (endpoint : Slice FiniteBinary64),
    reference.duration.Duration.from_bits word = ok (.Ok duration) ∧
      DecodedValues endpoint.val ∧ PolygonSlab.new duration endpoint = ok slab

theorem slab_origin_coherent (slab : PolygonSlab) (origin : SlabOrigin slab) :
    PeriodicReference.ValidValues slab.endpoint.val ∧ Duration.Valid slab.duration := by
  obtain ⟨word, duration, endpoint, decoded, nodes, constructed⟩ := origin
  have same : { duration, endpoint : PolygonSlab } = slab := by
    simpa only [PolygonSlab.new, Result.ok.injEq] using constructed
  rw [← same]
  have checked := Duration.from_bits_spec word
  simp only [decoded, spec_ok] at checked
  exact ⟨decoded_values_valid endpoint.val nodes, checked.2⟩

/-- Origins of the original stored occurrences establish the whole table invariant. -/
theorem coherent_slabs_of_origins (input : PolygonInput)
    (origins : ∀ index, index < input.slabs.val.length →
      SlabOrigin (PolygonConstructionAdmission.slabAt input index)) :
    PolygonConstruction.CoherentSlabs input := by
  intro index inside
  exact slab_origin_coherent _ (origins index inside)

end Navier.SourceProofs.Arithmetic.PolygonRepresentation

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonRepresentation.decoded_values_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonRepresentation.decoded_values_valid
/-- info: 'Navier.SourceProofs.Arithmetic.PolygonRepresentation.slab_origin_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonRepresentation.slab_origin_coherent
/-- info: 'Navier.SourceProofs.Arithmetic.PolygonRepresentation.coherent_slabs_of_origins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonRepresentation.coherent_slabs_of_origins
