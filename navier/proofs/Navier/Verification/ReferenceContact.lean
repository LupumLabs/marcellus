import Navier.Endpoint.Source
import Navier.Endpoint.Operator
import Navier.Verification.ReferenceDecision

/-! An exponential reference over the actual installed call's model, fields and interval.
Native construction admission and arithmetic interpretation remain external.
-/

namespace Navier.Verification.ReferenceContact

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Navier.Endpoint

variable [PublicTypes] [PublicOperations]

structure Bound {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    (contact : ObservedCaller.Contact initial policy value owner) (target : F64) (ring : Ring) : Type where
  actual : Caller.call initial target policy.val = ok (.Ok value, owner)
  operator : Operator.Matches initial.1.model ring
  dimension : ring.cells = policy.val.cells.val
  interval : Interval.AdmittedInterval
  target_eq : interval.val.target_time = target
  retained : NavierSource.hybrid.interval.DelayInterval.new initial.1.state.time target = ok (.Ok interval.val)
  built : delay.DelayBuilder.build
    ⟨initial.1.model, initial.1.initial_inventory, initial.1.tolerance, interval.val⟩ initial.1.state =
      ok (.Ok (owner.1.state, value.2.measured))

noncomputable def of_success {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (contact : ObservedCaller.Contact initial policy value owner)
    (target : F64) (operator : Operator.Admitted initial.1.model)
    (actual : Caller.call initial target policy.val = ok (.Ok value, owner)) :
    Bound contact target operator.ring := by
  apply Classical.choice
  obtain ⟨retained, shape, ready, built⟩ :=
    PublicExecution.success_trace initial.1 target policy initial.2 value owner.1 owner.2 actual
  have admitted := (PublicInterval.success_iff _ _ retained).mp ready
  exact ⟨⟨actual, operator.matches, congrArg UScalar.val shape.symm,
    ⟨retained, admitted.2.1⟩, admitted.2.2, ready, built⟩⟩

def Bound.request {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : Bound contact target ring) : Request := by
  have accepted := contact.installed.checked.inventory
  have sourceShape : (Construction.buffer initial.1.state).val.length = ring.cells := by
    have same := congrArg UScalar.val accepted.1.1.1
    simp only [Slice.len_val, Slice.length, PublicReturn.project, Adapter.words, List.length_map] at same
    exact same.trans bound.dimension.symm
  have candidateShape : (Construction.buffer owner.1.state).val.length = ring.cells := by
    have same := congrArg UScalar.val accepted.1.1.2
    simp only [Slice.len_val, Slice.length, PublicReturn.project, Adapter.words, List.length_map] at same
    exact same.trans bound.dimension.symm
  refine ⟨ring, ⟨Construction.buffer initial.1.state, sourceShape, ?_⟩,
    ⟨Construction.buffer owner.1.state, candidateShape, ?_⟩, bound.interval⟩
  · intro i
    have sourceInside : i.val < (Construction.buffer initial.1.state).val.length := by
      rw [sourceShape]; exact i.isLt
    have inside : i.val < (Adapter.words (Construction.buffer initial.1.state)).val.length := by
      simpa only [Adapter.words, List.length_map] using sourceInside
    have word := (accepted.1.2.1 i.val inside).1
    simpa [PublicReturn.project, Adapter.words, getElem!_pos, sourceInside] using word
  · intro i
    have sourceInside : i.val < (Construction.buffer initial.1.state).val.length := by
      rw [sourceShape]; exact i.isLt
    have inside : i.val < (Adapter.words (Construction.buffer initial.1.state)).val.length := by
      simpa only [Adapter.words, List.length_map] using sourceInside
    have word := (accepted.1.2.1 i.val inside).2
    have candidateInside : i.val < (Construction.buffer owner.1.state).val.length := by
      rw [candidateShape]; exact i.isLt
    simpa [PublicReturn.project, Adapter.words, getElem!_pos, candidateInside] using word

noncomputable def Bound.reference {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    ReferenceDecision.ConservativeReference (Endpoint.State ring) where
  inventory q := ∑ i, q i
  source := bound.request.source.real
  destination := ring.endpoint (bound.request.duration : ℝ) bound.request.source.real
  conserved := (ring.endpoint_mass _ _).symm

theorem Bound.source_input {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    bound.request.source.input = Construction.buffer initial.1.state := rfl

theorem Bound.candidate_input {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    bound.request.candidate.input = Construction.buffer owner.1.state := rfl

theorem Bound.rate_words {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    ring.right.val = initial.1.model.right_rate.bits ∧ ring.left.val = initial.1.model.left_rate.bits :=
  bound.operator.2

theorem Bound.installed_operator {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    Operator.Matches owner.1.model ring := by
  have framed : owner.1 = { initial.1 with state := owner.1.state, budget := owner.1.budget } :=
    contact.installed.frame
  have same := congrArg Simulation.model framed
  rw [same]
  exact bound.operator

theorem Bound.operator_unique {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring)
    (other : Ring) (matched : Operator.Matches initial.1.model other) : ring = other :=
  Operator.matches_unique bound.operator matched

theorem Bound.computed_duration {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    interval.DelayInterval.impl.duration bound.interval.val = ok bound.interval.val.duration ∧
      bound.request.duration = decode bound.interval.val.duration.bits :=
  bound.request.computed_duration

theorem Bound.duration_input {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    interval.duration_between initial.1.state.time target = ok bound.interval.val.duration :=
  ((PublicInterval.success_iff _ _ _).mp bound.retained).1

theorem Bound.inventory_iff {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    ReferenceDecision.inventory initial = ReferenceDecision.inventory owner ↔
      bound.request.source.mass = bound.request.candidate.mass := by
  rw [Field.mass_eq_iff, bound.source_input, bound.candidate_input]
  rfl

theorem Bound.reading_iff {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    reading.val = true ↔ bound.request.source.mass = bound.request.candidate.mass := by
  rw [PublicObservation.exact_inventory contact.witness reading]
  exact bound.inventory_iff

theorem Bound.endpoint_inventory_iff {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) :
    ReferenceDecision.inventory initial = ReferenceDecision.inventory owner ↔
      (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination := by
  rw [bound.inventory_iff]
  change _ ↔ (∑ i, bound.request.candidate.real i) =
    ∑ i, bound.request.ring.endpoint (bound.request.duration : ℝ) bound.request.source.real i
  rw [bound.request.ring.endpoint_mass, Field.real_mass, Field.real_mass]
  norm_cast
  exact eq_comm

theorem Bound.observation_agreement {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) (source : Selection.Checked)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    (ReferenceDecision.inventoryComparison source contact reading).observationsAgree = true ↔
      (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination := by
  rw [ReferenceDecision.inventory_observation]
  exact bound.endpoint_inventory_iff

theorem Bound.selection_agreement {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) (source : Selection.Checked)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    (ReferenceDecision.inventoryComparison source contact reading).selectionsAgree = true ↔
      (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination ∨
        source.output false = source.output true := by
  rw [ReferenceDecision.inventory_selection, bound.endpoint_inventory_iff]

theorem Bound.target_agreement {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    {target : F64} {ring : Ring} (bound : Bound contact target ring) (source : Selection.Checked)
    (original : continuation.DelayPlan) (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    ReferenceDecision.target source.output original reading.val = ReferenceDecision.target source.output original true ↔
      (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination ∨
        source.output false = source.output true ∨ original.exact = original.inexact := by
  rw [ReferenceDecision.inventory_target, bound.endpoint_inventory_iff]

theorem followed_target {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {second : Caller.Decision × Caller.Owner} {ring : Ring}
    (source : Selection.Checked) (original : continuation.DelayPlan)
    (followed : ObservedCaller.Followed (Selection.Routing.plan source.output original)
      initial policy value middle second)
    (bound : Bound followed.contact original.first ring)
    (agrees : (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination ∨
      source.output false = source.output true ∨ original.exact = original.inexact) :
    Caller.call middle (ReferenceDecision.target source.output original true) policy.val = ok second := by
  apply ReferenceDecision.followed_target source original followed
  rwa [bound.endpoint_inventory_iff]

end Navier.Verification.ReferenceContact

/-- info: 'Navier.Verification.ReferenceContact.of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.of_success

/-- info: 'Navier.Verification.ReferenceContact.Bound.source_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.source_input

/-- info: 'Navier.Verification.ReferenceContact.Bound.candidate_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.candidate_input

/-- info: 'Navier.Verification.ReferenceContact.Bound.computed_duration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.computed_duration

/-- info: 'Navier.Verification.ReferenceContact.Bound.inventory_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.inventory_iff

/-- info: 'Navier.Verification.ReferenceContact.Bound.reading_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.reading_iff

/-- info: 'Navier.Verification.ReferenceContact.Bound.endpoint_inventory_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.endpoint_inventory_iff

/-- info: 'Navier.Verification.ReferenceContact.Bound.observation_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.observation_agreement

/-- info: 'Navier.Verification.ReferenceContact.Bound.selection_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.selection_agreement

/-- info: 'Navier.Verification.ReferenceContact.Bound.target_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.target_agreement

/-- info: 'Navier.Verification.ReferenceContact.followed_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.followed_target

/-- info: 'Navier.Verification.ReferenceContact.Bound.duration_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.duration_input

/-- info: 'Navier.Verification.ReferenceContact.Bound.rate_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.rate_words

/-- info: 'Navier.Verification.ReferenceContact.Bound.installed_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.installed_operator

/-- info: 'Navier.Verification.ReferenceContact.Bound.operator_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceContact.Bound.operator_unique
