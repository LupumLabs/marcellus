import Navier.Channel3.CenteredSelectorGeometry

/-! Total meaning of actual compact centered queries, with stored advectors,
positive orientation and distinct lower/upper represented cuts. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (CenteredBoundary3 ChannelSide3)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredSelectors

open NeighborGeometry

def atEnd (grid : ChannelLayout3) (record : ChannelFace3) (forward : Bool) : Prop :=
  if forward then record.tail.val / nx grid % ny grid + 1 = rowCount grid record.axis
  else record.tail.val / nx grid % ny grid = 0

structure InteriorMeaning (grid : ChannelLayout3) (face : Usize) (component direction : Axis3)
    (forward : Bool) (minus plus first second : Usize) : Prop where
  minus_bound : minus.val < grid.faces.val
  plus_bound : plus.val < grid.faces.val
  face_position : face = if forward then minus else plus
  input_neighbor : ChannelLayout3.component_neighbor grid face direction forward =
    ok (some (if forward then plus else minus))
  positive_neighbor : ChannelLayout3.component_neighbor grid minus direction true = ok (some plus)
  contacts : ∃ origin : ChannelFace3,
    ChannelLayout3.face grid minus = ok (some origin) ∧ origin.axis = component ∧
      AdvectorContacts grid direction origin first second
  plus_component : ∃ record : ChannelFace3,
    ChannelLayout3.face grid plus = ok (some record) ∧ record.axis = component

def Meaning (grid : ChannelLayout3) (face : Usize) (record : ChannelFace3)
    (direction : Axis3) (forward : Bool) : CenteredBoundary3 → Prop
  | .Interior minus plus first second => InteriorMeaning grid face record.axis direction forward minus plus first second
  | .NormalCut tag stored => tag = side forward ∧ stored = face ∧ direction = .Y ∧
      record.axis = .Y ∧ atEnd grid record forward
  | .ClosedTangentialWall tag => tag = side forward ∧ direction = .Y ∧
      record.axis ≠ .Y ∧ atEnd grid record forward

theorem source_total_with_record (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (direction : Axis3) (forward : Bool)
    (inside : face.val < grid.faces.val)
    (decoded_call : ChannelLayout3.face grid face = ok (some record)) :
    ∃ result : CenteredBoundary3, source grid face direction forward = ok (some result) ∧
      Meaning grid face record direction forward result := by
  obtain ⟨neighbor, neighbor_call, returned⟩ := component_neighbor_total grid admitted face direction forward
  cases neighbor with
  | none =>
    obtain ⟨checkedRecord, checked_call, bounds⟩ := face_spec grid admitted face inside
    have same_record : checkedRecord = record := Option.some.inj (Result.ok.inj (checked_call.symm.trans decoded_call))
    subst checkedRecord
    obtain ⟨before, coordinates_call, _, cy, _, _⟩ := coordinates_spec grid admitted record.tail bounds.tail_bound
    have range := NeighborGeometry.decoded_range grid admitted record before bounds coordinates_call
    have missing := (missing_iff grid admitted face record before direction forward decoded_call coordinates_call range).mp neighbor_call
    have normal : direction = .Y := by
      cases direction <;> simp_all only [Missing, isNormal, Bool.false_eq_true, false_and]
    subst direction
    have boundary : atEnd grid record forward := by
      cases forward <;> simpa only [atEnd, Missing, isNormal, Bool.false_eq_true,
        ↓reduceIte, true_and, cy] using missing
    refine ⟨wallResult record.axis face forward,
      terminal_source grid admitted face record before forward decoded_call coordinates_call range missing neighbor_call, ?_⟩
    cases component_value : record.axis <;>
      simpa [wallResult, component_value, isNormal, Meaning] using boundary
  | some next =>
    obtain ⟨next_bound, firstRecord, nextRecord, first_call, next_call, component_value⟩ := returned next rfl
    have first_same : firstRecord = record := Option.some.inj (Result.ok.inj (first_call.symm.trans decoded_call))
    subst firstRecord
    cases forward with
    | true =>
      obtain ⟨origin, first, second, origin_call, contacts⟩ :=
        advector_contacts grid admitted face next direction inside neighbor_call
      have origin_same : origin = record := Option.some.inj (Result.ok.inj (origin_call.symm.trans decoded_call))
      refine ⟨.Interior face next first second,
        interior_source grid face next direction true record origin first second decoded_call neighbor_call
          (by simpa only [↓reduceIte] using origin_call) contacts.minus_call contacts.plus_call, ?_⟩
      exact ⟨inside, next_bound, rfl, neighbor_call, neighbor_call,
        ⟨origin, origin_call, by simp only [origin_same], contacts⟩,
        ⟨nextRecord, next_call, component_value⟩⟩
    | false =>
      have positive : ChannelLayout3.component_neighbor grid next direction true = ok (some face) := by
        simpa only [Bool.not_false] using neighbor_reverse grid admitted face next direction false inside neighbor_call
      obtain ⟨origin, first, second, origin_call, contacts⟩ :=
        advector_contacts grid admitted next face direction next_bound positive
      have origin_same : origin = nextRecord := Option.some.inj (Result.ok.inj (origin_call.symm.trans next_call))
      refine ⟨.Interior next face first second,
        interior_source grid face next direction false record origin first second decoded_call neighbor_call
          (by simpa only [Bool.false_eq_true, ↓reduceIte] using origin_call) contacts.minus_call contacts.plus_call, ?_⟩
      exact ⟨next_bound, inside, rfl, neighbor_call, positive,
        ⟨origin, origin_call, by simpa only [origin_same] using component_value, contacts⟩,
        ⟨record, decoded_call, rfl⟩⟩

/-- All admitted stored queries succeed with actual decoder and typed meaning. -/
theorem source_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (direction : Axis3) (forward : Bool) (inside : face.val < grid.faces.val) :
    ∃ record : ChannelFace3, ∃ result : CenteredBoundary3,
      ChannelLayout3.face grid face = ok (some record) ∧
      source grid face direction forward = ok (some result) ∧ Meaning grid face record direction forward result := by
  obtain ⟨record, decoded_call, _⟩ := face_spec grid admitted face inside
  obtain ⟨result, called, meaning⟩ := source_total_with_record grid admitted face record direction forward inside decoded_call
  exact ⟨record, result, decoded_call, called, meaning⟩

theorem source_none_iff (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (direction : Axis3) (forward : Bool) :
    source grid face direction forward = ok none ↔ grid.faces.val ≤ face.val := by
  constructor
  · intro absent
    by_contra outside
    obtain ⟨_, result, _, present, _⟩ := source_total grid admitted face direction forward (by omega)
    have impossible := Result.ok.inj (absent.symm.trans present)
    cases impossible
  · exact source_out_of_range grid face direction forward

theorem normalized_queries (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (component direction : Axis3) (forward : Bool) (minus plus first second : Usize)
    (meaning : InteriorMeaning grid face component direction forward minus plus first second) :
    source grid minus direction true = ok (some (.Interior minus plus first second)) ∧
      source grid plus direction false = ok (some (.Interior minus plus first second)) := by
  obtain ⟨origin, origin_call, _, contacts⟩ := meaning.contacts
  obtain ⟨last, last_call, _⟩ := meaning.plus_component
  have reverse : ChannelLayout3.component_neighbor grid plus direction false = ok (some minus) := by
    simpa only [Bool.not_true] using neighbor_reverse grid admitted minus plus direction true
      meaning.minus_bound meaning.positive_neighbor
  constructor
  · exact interior_source grid minus plus direction true origin origin first second origin_call
      meaning.positive_neighbor origin_call contacts.minus_call contacts.plus_call
  · exact interior_source grid plus minus direction false last origin first second last_call
      reverse origin_call contacts.minus_call contacts.plus_call

/-- The actual helper's two interior queries normalize to identical records. -/
theorem opposite_query (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Usize) (direction : Axis3) (forward : Bool)
    (inside : face.val < grid.faces.val)
    (called : source grid face direction forward = ok (some (.Interior minus plus first second))) :
    source grid minus direction true = ok (some (.Interior minus plus first second)) ∧
      source grid plus direction false = ok (some (.Interior minus plus first second)) := by
  obtain ⟨record, result, _, source_call, meaning⟩ := source_total grid admitted face direction forward inside
  have same : result = .Interior minus plus first second := Option.some.inj (Result.ok.inj (source_call.symm.trans called))
  subst result
  exact normalized_queries grid admitted face record.axis direction forward minus plus first second meaning

end Navier.Channel3.CenteredSelectors
