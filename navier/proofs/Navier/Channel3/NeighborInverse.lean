import Navier.Channel3.NeighborMeaning

/-! Actual source forward/backward inversion and the missing-wall equivalence. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.NeighborGeometry

theorem neighbor_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (axis : Axis3) (forward : Bool) (inside : face.val < grid.faces.val) :
    ∃ record : ChannelFace3, ∃ before : Triple, ∃ result : Option Usize,
      ChannelLayout3.face grid face = ok (some record) ∧ FaceBounds grid record ∧
      ChannelLayout3.coordinates grid record.tail = ok (some before) ∧
      ComponentRange grid record.axis before ∧
      ChannelLayout3.component_neighbor grid face axis forward = ok result ∧
      Meaning grid record.axis axis forward before result := by
  obtain ⟨record, decoded, bounds⟩ := face_spec grid admitted face inside
  obtain ⟨before, coordinates, _, _, _, _⟩ := coordinates_spec grid admitted record.tail bounds.tail_bound
  have range := decoded_range grid admitted record before bounds coordinates
  obtain ⟨result, source, meaning⟩ := neighbor_coordinates grid admitted face record before axis forward decoded coordinates range
  exact ⟨record, before, result, decoded, bounds, coordinates, range, source, meaning⟩

/-- A successful actual query is reversed by the opposite actual query. -/
theorem neighbor_reverse (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face next : Usize) (axis : Axis3) (forward : Bool) (inside : face.val < grid.faces.val)
    (source : ChannelLayout3.component_neighbor grid face axis forward = ok (some next)) :
    ChannelLayout3.component_neighbor grid next axis (!forward) = ok (some face) := by
  obtain ⟨record, before, result, decoded, bounds, coordinates, range, called, meaning⟩ :=
    neighbor_spec grid admitted face axis forward inside
  have result_value : result = some next := Result.ok.inj (called.symm.trans source)
  have successful : ¬Missing grid record.axis axis forward before ∧
      Successful grid record.axis axis forward before next := by
    simpa only [Meaning, result_value] using meaning
  obtain ⟨present, nextRecord, after, next_decoded, next_coordinates, next_axis, after_range, changed, _⟩ := successful
  obtain ⟨back, back_call, back_meaning⟩ := neighbor_coordinates grid admitted next nextRecord after axis (!forward)
    next_decoded next_coordinates (by simpa only [next_axis] using after_range)
  rw [next_axis] at back_meaning
  have reverse_present := reverse_not_missing grid record.axis axis forward before after range present changed
  cases back with
  | none => exact False.elim (reverse_present back_meaning)
  | some returnedFace =>
    obtain ⟨_, returnedRecord, returned, returned_decoded, returned_coordinates, returned_axis,
      _, reverse_changed, returned_bound⟩ := back_meaning
    have same_coordinates := changed_reverse grid admitted record.axis axis forward before after returned range present changed reverse_changed
    obtain ⟨checkedRecord, check_call, returned_bounds⟩ := face_spec grid admitted returnedFace returned_bound
    have record_same : checkedRecord = returnedRecord :=
      Option.some.inj (Result.ok.inj (check_call.symm.trans returned_decoded))
    subst checkedRecord
    have original_cell := encode_of_coordinates grid admitted record.tail bounds.tail_bound before coordinates
    have returned_cell := encode_of_coordinates grid admitted returnedRecord.tail returned_bounds.tail_bound returned returned_coordinates
    rw [same_coordinates] at returned_cell
    have same_tail : returnedRecord.tail = record.tail :=
      UScalar.eq_of_val_eq (returned_cell.symm.trans original_cell)
    have original_index := face_index_of_face grid admitted face inside record decoded
    have returned_index := face_index_of_face grid admitted returnedFace returned_bound returnedRecord returned_decoded
    rw [same_tail, returned_axis] at returned_index
    have same_face : returnedFace = face := Option.some.inj (Result.ok.inj (returned_index.symm.trans original_index))
    simpa only [same_face] using back_call

/-- Missing queries are exactly end rows in the closed Y direction. -/
theorem missing_iff (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (before : Triple) (axis : Axis3) (forward : Bool)
    (decoded : ChannelLayout3.face grid face = ok (some record))
    (coordinates : ChannelLayout3.coordinates grid record.tail = ok (some before))
    (range : ComponentRange grid record.axis before) :
    ChannelLayout3.component_neighbor grid face axis forward = ok none ↔
      Missing grid record.axis axis forward before := by
  obtain ⟨result, call, meaning⟩ := neighbor_coordinates grid admitted face record before axis forward decoded coordinates range
  cases result with
  | none => exact ⟨fun _ => meaning, fun _ => call⟩
  | some next =>
    constructor
    · intro absent
      rw [call] at absent
      cases absent
    · intro absent
      exact False.elim (meaning.1 absent)

/-- The absent normal neighbor and the separately tagged source wall query
refer to exactly the same end row. The coefficient remains One or Two. -/
theorem wall_missing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : FaceTable.Faces grid) (lower : Bool) :
    ChannelLayout3.component_neighbor grid (FaceTable.wordOfFin grid.faces face) .Y (!lower) = ok none ↔
      ∃ coefficient : WallCoefficient3, ChannelLayout3.wall grid (FaceTable.wordOfFin grid.faces face) lower = ok (some coefficient) := by
  let record := FaceTable.decoded grid admitted face
  have decoded := FaceTable.decoded_source grid admitted face
  obtain ⟨before, coordinates, _, cy, _, _⟩ := coordinates_spec grid admitted record.tail
    (FaceTable.decoded_bounds grid admitted face).tail_bound
  have range := decoded_range grid admitted record before (FaceTable.decoded_bounds grid admitted face) coordinates
  rw [missing_iff grid admitted _ record before .Y (!lower) decoded coordinates range, wall_spec]
  change Missing grid record.axis .Y (!lower) before ↔ ∃ coefficient, ok (wallFormula grid record lower) = ok (some coefficient)
  cases lower <;> simp only [Missing, isNormal, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, true_and, wallFormula, cy]
  all_goals split_ifs <;> simp_all

end Navier.Channel3.NeighborGeometry
