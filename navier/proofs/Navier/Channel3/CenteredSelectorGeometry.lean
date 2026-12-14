import Navier.Channel3.CenteredSelectorSource

/-! The two advector slots of every interior transfer are actual stored faces.
The Y proof uses the successful open-chain step, including normal ny=2 rows. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (CenteredBoundary3 ChannelSide3)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredSelectors

open NeighborGeometry

structure AdvectorContacts (grid : ChannelLayout3) (direction : Axis3)
    (origin : ChannelFace3) (minus plus : Usize) : Prop where
  minus_call : ChannelLayout3.face_index grid origin.tail direction = ok (some minus)
  plus_call : ChannelLayout3.face_index grid origin.head direction = ok (some plus)
  minus_bound : minus.val < grid.faces.val
  plus_bound : plus.val < grid.faces.val
  minus_component : ∃ record : ChannelFace3,
    ChannelLayout3.face grid minus = ok (some record) ∧ record.axis = direction
  plus_component : ∃ record : ChannelFace3,
    ChannelLayout3.face grid plus = ok (some record) ∧ record.axis = direction
  minus_tail : ∀ record : ChannelFace3,
    ChannelLayout3.face grid minus = ok (some record) → record.tail = origin.tail
  plus_tail : ∀ record : ChannelFace3,
    ChannelLayout3.face grid plus = ok (some record) → record.tail = origin.head

/-- A present positive neighbor supplies enough Y room for both actual
advector index calls. X/Z use the ordinary compact component codec. -/
theorem advector_contacts (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (minus plus : Usize) (direction : Axis3) (inside : minus.val < grid.faces.val)
    (neighbor_call : ChannelLayout3.component_neighbor grid minus direction true = ok (some plus)) :
    ∃ origin : ChannelFace3, ∃ first second : Usize,
      ChannelLayout3.face grid minus = ok (some origin) ∧
      AdvectorContacts grid direction origin first second := by
  obtain ⟨origin, before, result, decoded_call, bounds, coordinates_call, range, call, meaning⟩ :=
    neighbor_spec grid admitted minus direction true inside
  have same : result = some plus := Result.ok.inj (call.symm.trans neighbor_call)
  simp only [Meaning, same] at meaning
  have present : ¬Missing grid origin.axis direction true before := by
    exact meaning.1
  obtain ⟨headCoordinates, head_call, _, head_y, _, head_range⟩ :=
    coordinates_spec grid admitted origin.head bounds.head_bound
  have tail_digits := coordinates_digits grid admitted origin.tail bounds.tail_bound before coordinates_call
  have rows : direction = .Y →
      (component before 1).val < ny grid - 1 ∧ (component headCoordinates 1).val < ny grid - 1 := by
    intro normal
    subst direction
    have different : (component before 1).val + 1 ≠ rowCount grid origin.axis := by
      simpa only [Missing, isNormal, ↓reduceIte, true_and] using present
    have step : (component before 1).val + 1 < rowCount grid origin.axis := by
      have := range.2.1
      omega
    have head_row := head_row_of_source grid admitted minus origin inside decoded_call
    cases component_value : origin.axis <;>
      simp only [component_value, rowCount, isNormal, Bool.false_eq_true, ↓reduceIte,
        add_zero] at step head_row <;> omega
  have tail_range : ComponentRange grid direction before := by
    have full := coordinates_range grid origin.axis before range
    refine ⟨full.1, ?_, full.2.2⟩
    cases direction with
    | X => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using full.2.1
    | Y => simpa only [rowCount, isNormal, ↓reduceIte] using (rows rfl).1
    | Z => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using full.2.1
  have next_range : ComponentRange grid direction headCoordinates := by
    refine ⟨head_range.1, ?_, head_range.2.2⟩
    cases direction with
    | X => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using head_range.2.1
    | Y => simpa only [rowCount, isNormal, ↓reduceIte] using (rows rfl).2
    | Z => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using head_range.2.1
  obtain ⟨first, firstRecord, first_call, first_decoded, first_bound, first_axis, first_tail⟩ :=
    face_index_tail grid admitted direction origin.tail bounds.tail_bound before coordinates_call tail_range
  obtain ⟨second, secondRecord, second_call, second_decoded, second_bound, second_axis, second_tail⟩ :=
    face_index_tail grid admitted direction origin.head bounds.head_bound headCoordinates head_call next_range
  refine ⟨origin, first, second, decoded_call,
    ⟨first_call, second_call, first_bound, second_bound,
      ⟨firstRecord, first_decoded, first_axis⟩, ⟨secondRecord, second_decoded, second_axis⟩, ?_, ?_⟩⟩
  · intro record called
    have same_record : record = firstRecord := Option.some.inj (Result.ok.inj (called.symm.trans first_decoded))
    simpa only [same_record] using first_tail
  · intro record called
    have same_record : record = secondRecord := Option.some.inj (Result.ok.inj (called.symm.trans second_decoded))
    simpa only [same_record] using second_tail

end Navier.Channel3.CenteredSelectors
