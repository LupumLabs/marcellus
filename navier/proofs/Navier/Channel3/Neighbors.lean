import Navier.Channel3.Boundary

/-! Total, bounded interpretation of the actual same-component neighbor calls.
Closed Y decisions remain source decisions; no periodic Y equivalence is used. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

/-- The coordinate-level meaning of one periodic step. -/
def periodicDigit (count current : Nat) (forward : Bool) : Nat :=
  if forward then
    if current + 1 = count then 0 else current + 1
  else
    if current = 0 then count - 1 else current - 1

theorem periodic_digit_bound (count current : Nat) (positive : 0 < count)
    (inside : current < count) (forward : Bool) : periodicDigit count current forward < count := by
  cases forward <;> simp only [periodicDigit, Bool.false_eq_true, ↓reduceIte]
  · split <;> omega
  · split <;> omega

theorem periodic_digit_reverse (count current : Nat) (positive : 0 < count)
    (inside : current < count) (forward : Bool) :
    periodicDigit count (periodicDigit count current forward) (!forward) = current := by
  cases forward <;> simp only [periodicDigit, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  · split <;> rename_i zero
    · have step : count - 1 + 1 = count := Nat.sub_add_cancel (by omega)
      simp [step, zero]
    · have step : current - 1 + 1 = current := Nat.sub_add_cancel (by omega)
      rw [step, if_neg (by omega)]
  · split <;> rename_i wrap
    · simp only [↓reduceIte]; omega
    · rw [if_neg (by omega)]
      omega

/-- This expression is the checked scalar subexpression of the generated
neighbor body; the source theorem below unfolds that body and uses it directly. -/
def checkedPeriodicDigit (current count : Std.Usize) (forward : Bool) : Result Std.Usize :=
  if forward then do
    let successor ← current + 1#usize
    if successor = count then ok 0#usize else current + 1#usize
  else
    if current = 0#usize then count - 1#usize else current - 1#usize

theorem checked_periodic_digit_spec (current count : Std.Usize)
    (positive : 0 < count.val) (inside : current.val < count.val) (forward : Bool) :
    ∃ next : Std.Usize, checkedPeriodicDigit current count forward = ok next ∧
      next.val = periodicDigit count.val current.val forward ∧ next.val < count.val := by
  have bound := periodic_digit_bound count.val current.val positive inside forward
  have count_max : count.val ≤ Usize.max := by scalar_tac
  cases forward with
  | false =>
    by_cases zero : current = 0#usize
    · obtain ⟨next, subtracted, value, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
      have zero_value : current.val = 0 := by scalar_tac
      have exact_value : next.val = periodicDigit count.val current.val false := by
        simpa [periodicDigit, zero_value] using value
      refine ⟨next, ?_, exact_value, by simpa only [exact_value] using bound⟩
      simp only [checkedPeriodicDigit, Bool.false_eq_true, ↓reduceIte, zero, subtracted]
    · obtain ⟨next, subtracted, value, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := current) (y := 1#usize) (by scalar_tac))
      have nonzero_value : current.val ≠ 0 := by scalar_tac
      have exact_value : next.val = periodicDigit count.val current.val false := by
        simpa [periodicDigit, nonzero_value] using value
      refine ⟨next, ?_, exact_value, by simpa only [exact_value] using bound⟩
      simp only [checkedPeriodicDigit, Bool.false_eq_true, ↓reduceIte, zero, subtracted]
  | true =>
    obtain ⟨successor, added, value⟩ := spec_imp_exists
      (Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac))
    change successor.val = current.val + 1 at value
    by_cases wrap : successor = count
    · have exact_value : (0#usize).val = periodicDigit count.val current.val true := by
        have wrap_value : current.val + 1 = count.val := by scalar_tac
        simp [periodicDigit, wrap_value]
      refine ⟨0#usize, ?_, exact_value, by simpa only [exact_value] using bound⟩
      simp only [checkedPeriodicDigit, ↓reduceIte, added, bind_tc_ok, wrap]
    · have exact_value : successor.val = periodicDigit count.val current.val true := by
        have wrap_value : current.val + 1 ≠ count.val := by scalar_tac
        simpa [periodicDigit, wrap_value] using value
      refine ⟨successor, ?_, exact_value, by simpa only [exact_value] using bound⟩
      simp only [checkedPeriodicDigit, ↓reduceIte, added, bind_tc_ok, wrap]


theorem axis_index_spec (axis : Axis3) :
    ∃ index : Usize, Axis3.index axis = ok index ∧ index.val = (SourceBridge.position axis).val ∧ index.val < 3 := by
  cases axis
  · exact ⟨0#usize, rfl, rfl, by decide⟩
  · exact ⟨1#usize, rfl, rfl, by decide⟩
  · exact ⟨2#usize, rfl, rfl, by decide⟩

theorem coordinates_range_iff (grid : ChannelLayout3) (coordinates : Triple) :
    CoordinatesInRange grid coordinates ↔ ∀ index < 3,
      (component coordinates index).val < (component grid.shape index).val := by
  constructor
  · intro inside index bounded
    have choices : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases choices with rfl | rfl | rfl
    · exact inside.1
    · exact inside.2.1
    · exact inside.2.2
  · intro inside
    exact ⟨inside 0 (by decide), inside 1 (by decide), inside 2 (by decide)⟩

theorem axis_count_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (index : Nat) (inside : index < 3) : 0 < (component grid.shape index).val := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  rcases choices with rfl | rfl | rfl
  · have := admitted.nx_min; change 0 < nx grid; omega
  · have := admitted.ny_min; change 0 < ny grid; omega
  · have := admitted.nz_min; change 0 < nz grid; omega

/-- Every returned word has an actual source decoder contact and unchanged component. -/
def ReturnedInComponent (grid : ChannelLayout3) (axis : Axis3) (result : Option Usize) : Prop :=
  ∀ word, result = some word → word.val < grid.faces.val ∧
    ∃ record : ChannelFace3, ChannelLayout3.face grid word = ok (some record) ∧ record.axis = axis

/-- The final two actual source calls in every neighbor branch. -/
def neighborFinish (grid : ChannelLayout3) (axis : Axis3) (coordinates : Triple) : Result (Option Usize) := do
  let result ← ChannelLayout3.cell_index grid coordinates
  match result with
  | none => ok none
  | some tail => ChannelLayout3.face_index grid tail axis

theorem neighbor_finish_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (coordinates : Triple) :
    ∃ result : Option Usize, neighborFinish grid axis coordinates = ok result ∧ ReturnedInComponent grid axis result := by
  obtain ⟨cell, cell_call, _⟩ := cell_index_total grid admitted coordinates
  cases cell with
  | none => exact ⟨none, by simp only [neighborFinish, cell_call, bind_tc_ok], by simp [ReturnedInComponent]⟩
  | some tail =>
    obtain ⟨result, face_call, bound⟩ := face_index_total grid admitted tail axis
    refine ⟨result, by simp only [neighborFinish, cell_call, bind_tc_ok, face_call], ?_⟩
    intro word same
    refine ⟨bound word same, ?_⟩
    exact face_index_axis grid admitted tail word axis (by simpa only [same] using face_call)

/-- The actual closed-row branch, factored only for its bounded proof. -/
def normalFinish (grid : ChannelLayout3) (axis : Axis3) (coordinates : Triple)
    (rows : Usize) (forward : Bool) : Result (Option Usize) := do
  if forward then
    let current ← Std.Array.index_usize coordinates 1#usize
    let successor ← current + 1#usize
    if successor = rows then ok none else
      let advanced ← current + 1#usize
      let after ← Std.Array.update coordinates 1#usize advanced
      neighborFinish grid axis after
  else
    let current ← Std.Array.index_usize coordinates 1#usize
    if current = 0#usize then ok none else
      let next ← current - 1#usize
      let after ← Std.Array.update coordinates 1#usize next
      neighborFinish grid axis after

theorem normal_finish_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (coordinates : Triple) (range : CoordinatesInRange grid coordinates)
    (rows : Usize) (forward : Bool) :
    ∃ result : Option Usize, normalFinish grid axis coordinates rows forward = ok result ∧ ReturnedInComponent grid axis result := by
  cases forward with
  | false =>
    simp only [normalFinish, Bool.false_eq_true, ↓reduceIte,
      read_component coordinates 1#usize (by simp), bind_tc_ok, UScalar.ofNatCore_val_eq]
    by_cases zero : component coordinates 1 = 0#usize
    · exact ⟨none, by simp only [zero, ↓reduceIte], by simp [ReturnedInComponent]⟩
    · obtain ⟨next, subtracted, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := component coordinates 1) (y := 1#usize) (by scalar_tac))
      obtain ⟨after, updated, _⟩ := spec_imp_exists
        (Std.Array.update_spec coordinates 1#usize next (by simp))
      obtain ⟨result, finish, bounded⟩ := neighbor_finish_total grid admitted axis after
      exact ⟨result, by simp only [zero, ↓reduceIte, subtracted, updated, bind_tc_ok, finish], bounded⟩
  | true =>
    obtain ⟨next, added, _⟩ := successor_spec (component coordinates 1) (component grid.shape 1) range.2.1
    simp only [normalFinish, ↓reduceIte, read_component coordinates 1#usize (by simp),
      bind_tc_ok, UScalar.ofNatCore_val_eq, added]
    by_cases end_row : next = rows
    · exact ⟨none, by simp only [end_row, ↓reduceIte], by simp [ReturnedInComponent]⟩
    · obtain ⟨after, updated, _⟩ := spec_imp_exists
        (Std.Array.update_spec coordinates 1#usize next (by simp))
      obtain ⟨result, finish, bounded⟩ := neighbor_finish_total grid admitted axis after
      exact ⟨result, by simp only [end_row, ↓reduceIte, updated, bind_tc_ok, finish], bounded⟩

/-- The actual periodic X/Z branch, with its original dynamic array index. -/
def horizontalFinish (grid : ChannelLayout3) (axis : Axis3) (coordinates : Triple)
    (direction : Usize) (forward : Bool) : Result (Option Usize) := do
  let after ← if forward then do
    let current ← Std.Array.index_usize coordinates direction
    let successor ← current + 1#usize
    let count ← Std.Array.index_usize grid.shape direction
    let advanced ← if successor = count then ok 0#usize else current + 1#usize
    Std.Array.update coordinates direction advanced
  else do
    let current ← Std.Array.index_usize coordinates direction
    let next ← if current = 0#usize then do
      let count ← Std.Array.index_usize grid.shape direction
      count - 1#usize
    else current - 1#usize
    Std.Array.update coordinates direction next
  neighborFinish grid axis after

theorem horizontal_finish_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (coordinates : Triple) (range : CoordinatesInRange grid coordinates)
    (direction : Usize) (bounded : direction.val < 3) (forward : Bool) :
    ∃ result : Option Usize, horizontalFinish grid axis coordinates direction forward = ok result ∧ ReturnedInComponent grid axis result := by
  have current_inside := (coordinates_range_iff grid coordinates).mp range direction.val bounded
  have count_positive := axis_count_positive grid admitted direction.val bounded
  obtain ⟨next, stepped, _, _⟩ := checked_periodic_digit_spec
    (component coordinates direction.val) (component grid.shape direction.val) count_positive current_inside forward
  obtain ⟨after, updated, _⟩ := spec_imp_exists
    (Std.Array.update_spec coordinates direction next (by simpa using bounded))
  have branch : (if forward then do
      let current ← Std.Array.index_usize coordinates direction
      let successor ← current + 1#usize
      let count ← Std.Array.index_usize grid.shape direction
      let next ← if successor = count then ok 0#usize else current + 1#usize
      Std.Array.update coordinates direction next
    else do
      let current ← Std.Array.index_usize coordinates direction
      let next ← if current = 0#usize then do
        let count ← Std.Array.index_usize grid.shape direction
        count - 1#usize
      else current - 1#usize
      Std.Array.update coordinates direction next) = ok after := by
    have lifted : (do
        let digit ← checkedPeriodicDigit (component coordinates direction.val)
          (component grid.shape direction.val) forward
        Std.Array.update coordinates direction digit) = ok after := by
      rw [stepped, bind_tc_ok, updated]
    cases forward
    · simp only [Bool.false_eq_true, ↓reduceIte, read_component coordinates direction bounded,
        read_component grid.shape direction bounded, bind_tc_ok]
      simp only [checkedPeriodicDigit, Bool.false_eq_true, ↓reduceIte] at lifted
      split <;> rename_i zero
      · simpa only [zero, ↓reduceIte] using lifted
      · simpa only [zero, ↓reduceIte] using lifted
    · simp only [↓reduceIte, read_component coordinates direction bounded,
        read_component grid.shape direction bounded, bind_tc_ok]
      simpa only [checkedPeriodicDigit, ↓reduceIte, bind_assoc_eq] using lifted
  obtain ⟨result, finish, outcome⟩ := neighbor_finish_total grid admitted axis after
  exact ⟨result, by simp only [horizontalFinish, branch, bind_tc_ok, finish], outcome⟩

/-- Every actual neighbor call is total; successful results keep the component
and use a bounded word in the same compact source vector. -/
theorem component_neighbor_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (axis : Axis3) (forward : Bool) :
    ∃ result : Option Usize, ChannelLayout3.component_neighbor grid face axis forward = ok result ∧
      ∀ word, result = some word → word.val < grid.faces.val ∧
        ∃ first second : ChannelFace3,
          ChannelLayout3.face grid face = ok (some first) ∧
          ChannelLayout3.face grid word = ok (some second) ∧ second.axis = first.axis := by
  by_cases inside : face.val < grid.faces.val
  · obtain ⟨decoded, face_call, bounds⟩ := face_spec grid admitted face inside
    obtain ⟨c, coord_call, _, _, _, range⟩ := coordinates_spec grid admitted decoded.tail bounds.tail_bound
    obtain ⟨index, indexed, _, index_bound⟩ := axis_index_spec axis
    obtain ⟨rows, rows_call, _⟩ := row_call_spec grid admitted decoded.axis
    have rows_expanded : (if isNormal decoded.axis then do
        let count ← Std.Array.index_usize grid.shape 1#usize
        count - 1#usize
      else Std.Array.index_usize grid.shape 1#usize) = ok rows := by
      simpa only [rowCall, equality_y, bind_tc_ok] using rows_call
    have completed : ∃ result : Option Usize,
        (if isNormal axis then normalFinish grid decoded.axis c rows forward
          else horizontalFinish grid decoded.axis c index forward) = ok result ∧
        ReturnedInComponent grid decoded.axis result := by
      cases axis
      · exact horizontal_finish_total grid admitted decoded.axis c range index index_bound forward
      · exact normal_finish_total grid admitted decoded.axis c range rows forward
      · exact horizontal_finish_total grid admitted decoded.axis c range index index_bound forward
    obtain ⟨result, call, outcome⟩ := completed
    refine ⟨result, ?_, ?_⟩
    · simp only [normalFinish, horizontalFinish, neighborFinish] at call
      simp only [ChannelLayout3.component_neighbor, face_call, coord_call, indexed,
        equality_y, rows_expanded, bind_tc_ok]
      convert call using 1; with_unfolding_all rfl
    · intro word same
      obtain ⟨bound, second, source, same_axis⟩ := outcome word same
      exact ⟨bound, decoded, second, face_call, source, same_axis⟩
  · exact ⟨none, by simp only [ChannelLayout3.component_neighbor,
      face_out_of_range grid face (by omega), bind_tc_ok], by simp⟩

end Navier.Channel3
