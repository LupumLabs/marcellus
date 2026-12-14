import Navier.Channel3.NeighborSteps

/-! The checked source update has exactly the partial coordinate-step meaning.
Successful updates retain the real decoded component/cell; missing Y neighbors
are exactly the appropriate end row. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.NeighborGeometry

/-- Exact factoring of the emitted body after its two decoded source calls. -/
theorem source_factor (grid : ChannelLayout3) (face : Usize) (record : ChannelFace3)
    (before : Triple) (axis : Axis3) (forward : Bool)
    (decoded : ChannelLayout3.face grid face = ok (some record))
    (coordinates : ChannelLayout3.coordinates grid record.tail = ok (some before)) :
    ChannelLayout3.component_neighbor grid face axis forward = (do
      let index ← Axis3.index axis
      let rows ← rowCall grid record.axis
      if isNormal axis then normalFinish grid record.axis before rows forward
      else horizontalFinish grid record.axis before index forward) := by
  simp only [ChannelLayout3.component_neighbor, decoded, coordinates, rowCall, equality_y,
    bind_tc_ok, normalFinish, horizontalFinish, neighborFinish]
  with_unfolding_all rfl

def Successful (grid : ChannelLayout3) (componentAxis axis : Axis3) (forward : Bool)
    (before : Triple) (next : Usize) : Prop :=
  ∃ record : ChannelFace3, ∃ after : Triple,
    ChannelLayout3.face grid next = ok (some record) ∧
    ChannelLayout3.coordinates grid record.tail = ok (some after) ∧ record.axis = componentAxis ∧
    ComponentRange grid componentAxis after ∧ Changed grid axis forward before after ∧ next.val < grid.faces.val

def Meaning (grid : ChannelLayout3) (componentAxis axis : Axis3) (forward : Bool)
    (before : Triple) (result : Option Usize) : Prop :=
  match result with
  | none => Missing grid componentAxis axis forward before
  | some next => ¬Missing grid componentAxis axis forward before ∧ Successful grid componentAxis axis forward before next

private theorem finish_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (componentAxis : Axis3) (after : Triple) (range : ComponentRange grid componentAxis after) :
    ∃ next : Usize, ∃ record : ChannelFace3,
      neighborFinish grid componentAxis after = ok (some next) ∧
      ChannelLayout3.face grid next = ok (some record) ∧ record.axis = componentAxis ∧
      ChannelLayout3.coordinates grid record.tail = ok (some after) ∧ next.val < grid.faces.val := by
  obtain ⟨tail, indexed, coordinates, _, tail_bound⟩ := cell_index_coordinates_roundtrip grid admitted after
    (coordinates_range grid componentAxis after range)
  obtain ⟨next, record, face_index, face_call, bound, axis_value, tail_value⟩ :=
    face_index_tail grid admitted componentAxis tail tail_bound after coordinates range
  exact ⟨next, record, by simp only [neighborFinish, indexed, bind_tc_ok, face_index],
    face_call, axis_value, by simpa only [tail_value] using coordinates, bound⟩

private theorem changed_of_set (grid : ChannelLayout3) (axis : Axis3) (forward : Bool)
    (before : Triple) (index next : Usize) (index_value : index.val = position axis)
    (next_value : next.val = digit grid axis forward (component before (position axis)).val) :
    Changed grid axis forward before (Std.Array.set before index next) := by
  intro i hi
  have at_position : (component (Std.Array.set before index next) i).val =
      if index.val = i then next.val else (component before i).val := by
    rw [component_set before index next i hi]
    split <;> rfl
  simpa only [index_value, next_value] using at_position

private theorem horizontal_from_update (grid : ChannelLayout3) (componentAxis : Axis3)
    (before : Triple) (index : Usize) (forward : Bool) (next : Usize) (after : Triple)
    (bounded : index.val < 3)
    (stepped : checkedPeriodicDigit (component before index.val) (component grid.shape index.val) forward = ok next)
    (updated : Std.Array.update before index next = ok after) :
    horizontalFinish grid componentAxis before index forward = neighborFinish grid componentAxis after := by
  have branch : (if forward then do
      let current ← Std.Array.index_usize before index
      let successor ← current + 1#usize
      let count ← Std.Array.index_usize grid.shape index
      let advanced ← if successor = count then ok 0#usize else current + 1#usize
      Std.Array.update before index advanced
    else do
      let current ← Std.Array.index_usize before index
      let nextDigit ← if current = 0#usize then do
        let count ← Std.Array.index_usize grid.shape index
        count - 1#usize
      else current - 1#usize
      Std.Array.update before index nextDigit) = ok after := by
    have lifted : (do
        let value ← checkedPeriodicDigit (component before index.val) (component grid.shape index.val) forward
        Std.Array.update before index value) = ok after := by rw [stepped, bind_tc_ok, updated]
    cases forward
    · simp only [Bool.false_eq_true, ↓reduceIte, read_component before index bounded,
        read_component grid.shape index bounded, bind_tc_ok]
      simp only [checkedPeriodicDigit, Bool.false_eq_true, ↓reduceIte] at lifted
      split <;> rename_i zero
      · simpa only [zero, ↓reduceIte] using lifted
      · simpa only [zero, ↓reduceIte] using lifted
    · simp only [↓reduceIte, read_component before index bounded,
        read_component grid.shape index bounded, bind_tc_ok]
      simpa only [checkedPeriodicDigit, ↓reduceIte, bind_assoc_eq] using lifted
  simp only [horizontalFinish, branch, bind_tc_ok]

private theorem horizontal_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (componentAxis axis : Axis3) (forward : Bool) (before : Triple)
    (range : ComponentRange grid componentAxis before) (index : Usize)
    (index_value : index.val = position axis) (bounded : index.val < 3) (horizontal : isNormal axis = false) :
    ∃ next : Usize, horizontalFinish grid componentAxis before index forward = ok (some next) ∧
      Successful grid componentAxis axis forward before next := by
  have physical := coordinates_range grid componentAxis before range
  have current_inside := (coordinates_range_iff grid before).mp physical index.val bounded
  obtain ⟨digitWord, stepped, digit_value, digit_inside⟩ := checked_periodic_digit_spec
    (component before index.val) (component grid.shape index.val)
    (axis_count_positive grid admitted index.val bounded) current_inside forward
  let after := Std.Array.set before index digitWord
  have updated : Std.Array.update before index digitWord = ok after := by
    obtain ⟨output, call, same⟩ := spec_imp_exists (Std.Array.update_spec before index digitWord (by simpa using bounded))
    simpa only [same] using call
  have same_count : entryCount grid componentAxis index.val = (component grid.shape index.val).val := by
    rw [index_value]
    cases axis with
    | X => rfl
    | Y => cases horizontal
    | Z => rfl
  have after_range : ComponentRange grid componentAxis after :=
    updated_range grid componentAxis before range index digitWord (by simpa only [same_count] using digit_inside)
  have value : digitWord.val = digit grid axis forward (component before (position axis)).val := by
    simpa only [digit, horizontal, Bool.false_eq_true, ↓reduceIte, index_value] using digit_value
  have changed := changed_of_set grid axis forward before index digitWord index_value value
  obtain ⟨next, record, finish, face_call, axis_value, coord_call, next_bound⟩ := finish_spec grid admitted componentAxis after after_range
  exact ⟨next, (horizontal_from_update grid componentAxis before index forward digitWord after bounded stepped updated).trans finish,
    record, after, face_call, coord_call, axis_value, after_range, changed, next_bound⟩

private theorem normal_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (componentAxis : Axis3) (forward : Bool) (before : Triple)
    (range : ComponentRange grid componentAxis before) (rows : Usize) (rows_value : rows.val = rowCount grid componentAxis) :
    ∃ result : Option Usize, normalFinish grid componentAxis before rows forward = ok result ∧
      Meaning grid componentAxis .Y forward before result := by
  have physical := coordinates_range grid componentAxis before range
  cases forward with
  | false =>
    by_cases zero : component before 1 = 0#usize
    · refine ⟨none, ?_, ?_⟩
      · simp only [normalFinish, Bool.false_eq_true, ↓reduceIte, read_component before 1#usize (by simp),
          UScalar.ofNatCore_val_eq, bind_tc_ok, zero]
      · change Missing grid componentAxis .Y false before
        simp only [Missing, isNormal, Bool.false_eq_true, ↓reduceIte, true_and]
        scalar_tac
    · obtain ⟨nextDigit, subtracted, value⟩ := spec_imp_exists
        (Usize.sub_spec (x := component before 1) (y := 1#usize) (by scalar_tac))
      have digit_value : nextDigit.val = digit grid .Y false (component before (position .Y)).val := by
        simpa only [digit, isNormal, position, SourceBridge.position, Fin.val_one,
          Bool.false_eq_true, ↓reduceIte, UScalar.ofNatCore_val_eq] using value.1
      let after := Std.Array.set before 1#usize nextDigit
      have updated : Std.Array.update before 1#usize nextDigit = ok after := by
        obtain ⟨output, call, same⟩ := spec_imp_exists (Std.Array.update_spec before 1#usize nextDigit (by simp))
        simpa only [same] using call
      have after_range : ComponentRange grid componentAxis after := by
        apply updated_range grid componentAxis before range 1#usize nextDigit
        simp only [entryCount, UScalar.ofNatCore_val_eq, one_ne_zero, ↓reduceIte]
        have := range.2.1
        have := value.1
        scalar_tac
      have changed := changed_of_set grid .Y false before 1#usize nextDigit rfl digit_value
      obtain ⟨next, record, finish, face_call, axis_value, coord_call, next_bound⟩ := finish_spec grid admitted componentAxis after after_range
      refine ⟨some next, ?_, ?_⟩
      · simp only [normalFinish, Bool.false_eq_true, ↓reduceIte, read_component before 1#usize (by simp),
          UScalar.ofNatCore_val_eq, bind_tc_ok, zero, subtracted, updated, finish]
      · refine ⟨?_, record, after, face_call, coord_call, axis_value, after_range, changed, next_bound⟩
        simp only [Missing, isNormal, Bool.false_eq_true, ↓reduceIte, true_and]
        scalar_tac
  | true =>
    obtain ⟨nextDigit, added, value⟩ := successor_spec (component before 1) (component grid.shape 1) physical.2.1
    by_cases end_row : nextDigit = rows
    · refine ⟨none, ?_, ?_⟩
      · simp only [normalFinish, ↓reduceIte, read_component before 1#usize (by simp),
          UScalar.ofNatCore_val_eq, bind_tc_ok, added, end_row]
      · change Missing grid componentAxis .Y true before
        simp only [Missing, isNormal, ↓reduceIte, true_and]
        have := congrArg UScalar.val end_row
        omega
    · let after := Std.Array.set before 1#usize nextDigit
      have updated : Std.Array.update before 1#usize nextDigit = ok after := by
        obtain ⟨output, call, same⟩ := spec_imp_exists (Std.Array.update_spec before 1#usize nextDigit (by simp))
        simpa only [same] using call
      have after_range : ComponentRange grid componentAxis after := by
        apply updated_range grid componentAxis before range 1#usize nextDigit
        simp only [entryCount, UScalar.ofNatCore_val_eq, one_ne_zero, ↓reduceIte]
        have different : nextDigit.val ≠ rows.val := by
          intro same
          exact end_row (UScalar.eq_of_val_eq same)
        have := range.2.1
        omega
      have digit_value : nextDigit.val = digit grid .Y true (component before (position .Y)).val := value
      have changed := changed_of_set grid .Y true before 1#usize nextDigit rfl digit_value
      obtain ⟨next, record, finish, face_call, axis_value, coord_call, next_bound⟩ := finish_spec grid admitted componentAxis after after_range
      refine ⟨some next, ?_, ?_⟩
      · simp only [normalFinish, ↓reduceIte, read_component before 1#usize (by simp),
          UScalar.ofNatCore_val_eq, bind_tc_ok, added, end_row, updated, finish]
      · refine ⟨?_, record, after, face_call, coord_call, axis_value, after_range, changed, next_bound⟩
        simp only [Missing, isNormal, ↓reduceIte, true_and]
        intro missing
        exact end_row (UScalar.eq_of_val_eq (by omega))

/-- Exact result classification from actual source face/cell contacts. -/
theorem neighbor_coordinates (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (before : Triple) (axis : Axis3) (forward : Bool)
    (decoded : ChannelLayout3.face grid face = ok (some record))
    (coordinates : ChannelLayout3.coordinates grid record.tail = ok (some before))
    (range : ComponentRange grid record.axis before) :
    ∃ result : Option Usize, ChannelLayout3.component_neighbor grid face axis forward = ok result ∧
      Meaning grid record.axis axis forward before result := by
  obtain ⟨index, indexed, index_value, bounded⟩ := axis_index_spec axis
  obtain ⟨rows, rows_call, rows_value⟩ := row_call_spec grid admitted record.axis
  rw [source_factor grid face record before axis forward decoded coordinates, indexed, bind_tc_ok, rows_call, bind_tc_ok]
  cases axis with
  | X =>
    obtain ⟨next, call, meaning⟩ := horizontal_meaning grid admitted record.axis .X forward before range index index_value bounded rfl
    exact ⟨some next, call, by exact ⟨by simp only [Missing, isNormal, Bool.false_eq_true, false_and, not_false_eq_true], meaning⟩⟩
  | Y => exact normal_meaning grid admitted record.axis forward before range rows rows_value
  | Z =>
    obtain ⟨next, call, meaning⟩ := horizontal_meaning grid admitted record.axis .Z forward before range index index_value bounded rfl
    exact ⟨some next, call, by exact ⟨by simp only [Missing, isNormal, Bool.false_eq_true, false_and, not_false_eq_true], meaning⟩⟩

end Navier.Channel3.NeighborGeometry
