import Navier.Grid3.FaceTable

/-!
Periodic translations of the admitted `Layout3` finite cell table commute.
The coordinate updates and encoded cells come from successful actual neighbor
calls. This is an integer topology law; exact coefficients, binary64 stencil
arithmetic, geometry and complete Stokes steps are outside its scope.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.Translations

open FaceTable

noncomputable section

private theorem triple_ext (left right : Triple)
    (same : ∀ position < 3,
      (component left position).val = (component right position).val) : left = right := by
  apply Subtype.ext
  apply List.ext_getElem (by simp)
  intro position hl hr
  apply UScalar.eq_of_val_eq
  have inside : position < 3 := by simpa using hl
  simpa only [component, getElem!_pos left.val position hl,
    getElem!_pos right.val position hr] using same position inside

private theorem periodic_update_commute (grid : Layout3)
    (axis : Axis3) (forward : Bool) (other : Axis3) (otherForward : Bool)
    (different : axis ≠ other) (before alongAxis alongOther left right : Triple)
    (firstAxis : PeriodicUpdate grid before alongAxis axis forward)
    (firstOther : PeriodicUpdate grid before alongOther other otherForward)
    (otherThenAxis : PeriodicUpdate grid alongOther left axis forward)
    (axisThenOther : PeriodicUpdate grid alongAxis right other otherForward) : left = right := by
  have axis_inside : axisNumber axis < 3 := by cases axis <;> decide
  have other_inside : axisNumber other < 3 := by cases other <;> decide
  have differentNumber : axisNumber axis ≠ axisNumber other := by
    cases axis <;> cases other <;> simp_all [axisNumber]
  apply triple_ext
  intro position inside
  have firstAxisAt := firstAxis position inside
  have firstOtherAt := firstOther position inside
  have axisUnchanged := firstOther (axisNumber axis) axis_inside
  have otherUnchanged := firstAxis (axisNumber other) other_inside
  have leftAt := otherThenAxis position inside
  have rightAt := axisThenOther position inside
  simp only [if_neg (Ne.symm differentNumber)] at axisUnchanged
  simp only [if_neg differentNumber] at otherUnchanged
  by_cases selectedAxis : axisNumber axis = position
  · have notOther : axisNumber other ≠ position := by
      intro selectedOther
      exact differentNumber (selectedAxis.trans selectedOther.symm)
    simp only [if_pos selectedAxis, if_neg notOther] at firstAxisAt leftAt rightAt
    rw [axisUnchanged] at leftAt
    exact leftAt.trans (rightAt.trans firstAxisAt).symm
  · by_cases selectedOther : axisNumber other = position
    · simp only [if_neg selectedAxis, if_pos selectedOther] at firstOtherAt leftAt rightAt
      rw [otherUnchanged] at rightAt
      exact (leftAt.trans firstOtherAt).trans rightAt.symm
    · simp only [if_neg selectedAxis, if_neg selectedOther] at firstAxisAt firstOtherAt leftAt rightAt
      exact (leftAt.trans firstOtherAt).trans (rightAt.trans firstAxisAt).symm

/-- Decode and encode certificates for the neighbor selected by `FaceTable`,
with the input triple identified through the actual decoder call. -/
private theorem neighbor_coordinates (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) (before : Triple)
    (axis : Axis3) (forward : Bool)
    (decoded : Layout3.coordinates grid (wordOfFin grid.cells cell) = ok (some before)) :
    ∃ after : Triple,
      Layout3.coordinates grid
        (wordOfFin grid.cells (neighbor grid admitted axis forward cell)) = ok (some after) ∧
      PeriodicUpdate grid before after axis forward ∧
      (neighbor grid admitted axis forward cell).val = Navier.Grid3.encode grid after := by
  obtain ⟨sourceBefore, after, next, sourceDecoded, _, called, nextDecoded, _, changed,
    value, _⟩ := neighbor_spec grid admitted (wordOfFin grid.cells cell) axis forward
      (by simpa only [wordOfFin_val] using cell.isLt)
  have before_same : sourceBefore = before :=
    Option.some.inj (Result.ok.inj (sourceDecoded.symm.trans decoded))
  subst sourceBefore
  have next_same : next = wordOfFin grid.cells (neighbor grid admitted axis forward cell) :=
    Option.some.inj (Result.ok.inj
      (called.symm.trans (neighbor_source grid admitted axis forward cell)))
  rw [next_same] at nextDecoded
  rw [next_same, wordOfFin_val] at value
  exact ⟨after, nextDecoded, changed, value⟩

/-- Any two source-derived periodic neighbor translations commute, including
opposite directions on the same axis and wrap at any coordinate boundary. -/
theorem neighbor_commute (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (other : Axis3) (otherForward : Bool)
    (cell : Cells grid) :
    neighbor grid admitted axis forward (neighbor grid admitted other otherForward cell) =
      neighbor grid admitted other otherForward (neighbor grid admitted axis forward cell) := by
  by_cases same : axis = other
  · subst other
    cases forward <;> cases otherForward
    · rfl
    · exact (neighbor_reverse grid admitted axis true cell).trans
        (neighbor_reverse grid admitted axis false cell).symm
    · exact (neighbor_reverse grid admitted axis false cell).trans
        (neighbor_reverse grid admitted axis true cell).symm
    · rfl
  · obtain ⟨before, decoded, _, _, _, _⟩ :=
      coordinates_spec grid admitted (wordOfFin grid.cells cell)
        (by simpa only [wordOfFin_val] using cell.isLt)
    obtain ⟨alongAxis, axisDecoded, firstAxis, _⟩ :=
      neighbor_coordinates grid admitted cell before axis forward decoded
    obtain ⟨alongOther, otherDecoded, firstOther, _⟩ :=
      neighbor_coordinates grid admitted cell before other otherForward decoded
    obtain ⟨left, _, otherThenAxis, leftValue⟩ :=
      neighbor_coordinates grid admitted (neighbor grid admitted other otherForward cell)
        alongOther axis forward otherDecoded
    obtain ⟨right, _, axisThenOther, rightValue⟩ :=
      neighbor_coordinates grid admitted (neighbor grid admitted axis forward cell)
        alongAxis other otherForward axisDecoded
    have final_same := periodic_update_commute grid axis forward other otherForward same
      before alongAxis alongOther left right firstAxis firstOther otherThenAxis axisThenOther
    apply Fin.ext
    exact leftValue.trans ((congrArg (Navier.Grid3.encode grid) final_same).trans rightValue.symm)

/-- The actual four calls in either ordering succeed and return one identical
final word, with all intermediate and final words still in the cell domain. -/
theorem neighbor_commute_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (other : Axis3) (otherForward : Bool)
    (cell : Cells grid) :
    ∃ alongAxis alongOther common : Usize,
      Layout3.neighbor grid (wordOfFin grid.cells cell) axis forward = ok (some alongAxis) ∧
      Layout3.neighbor grid (wordOfFin grid.cells cell) other otherForward = ok (some alongOther) ∧
      Layout3.neighbor grid alongAxis other otherForward = ok (some common) ∧
      Layout3.neighbor grid alongOther axis forward = ok (some common) ∧
      alongAxis.val < grid.cells.val ∧ alongOther.val < grid.cells.val ∧
      common.val < grid.cells.val := by
  refine ⟨wordOfFin grid.cells (neighbor grid admitted axis forward cell),
    wordOfFin grid.cells (neighbor grid admitted other otherForward cell),
    wordOfFin grid.cells
      (neighbor grid admitted axis forward (neighbor grid admitted other otherForward cell)),
    neighbor_source grid admitted axis forward cell,
    neighbor_source grid admitted other otherForward cell, ?_,
    neighbor_source grid admitted axis forward (neighbor grid admitted other otherForward cell),
    ?_, ?_, ?_⟩
  · rw [neighbor_commute grid admitted axis forward other otherForward cell]
    exact neighbor_source grid admitted other otherForward (neighbor grid admitted axis forward cell)
  · simpa only [wordOfFin_val] using (neighbor grid admitted axis forward cell).isLt
  · simpa only [wordOfFin_val] using (neighbor grid admitted other otherForward cell).isLt
  · simpa only [wordOfFin_val] using
      (neighbor grid admitted axis forward (neighbor grid admitted other otherForward cell)).isLt

/-- Source-call commutation for an original machine-word input, without a
premise about either neighbor result or the commutation law. -/
theorem neighbor_commute_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Usize) (axis : Axis3) (forward : Bool) (other : Axis3) (otherForward : Bool)
    (inside : cell.val < grid.cells.val) :
    ∃ alongAxis alongOther common : Usize,
      Layout3.neighbor grid cell axis forward = ok (some alongAxis) ∧
      Layout3.neighbor grid cell other otherForward = ok (some alongOther) ∧
      Layout3.neighbor grid alongAxis other otherForward = ok (some common) ∧
      Layout3.neighbor grid alongOther axis forward = ok (some common) ∧
      alongAxis.val < grid.cells.val ∧ alongOther.val < grid.cells.val ∧
      common.val < grid.cells.val := by
  let finiteCell : Cells grid := ⟨cell.val, inside⟩
  have same : wordOfFin grid.cells finiteCell = cell := by
    apply UScalar.eq_of_val_eq
    exact wordOfFin_val grid.cells finiteCell
  simpa only [same] using
    neighbor_commute_source grid admitted axis forward other otherForward finiteCell

/-- info: 'Navier.Grid3.Translations.neighbor_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Translations.neighbor_commute

/-- info: 'Navier.Grid3.Translations.neighbor_commute_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Translations.neighbor_commute_source

/-- info: 'Navier.Grid3.Translations.neighbor_commute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Translations.neighbor_commute_spec

end
end Navier.Grid3.Translations
