import Navier.Spatial.Barycentric
import Navier.Endpoint.Bounds

/-! Face readouts of cell amounts, with full-field error bounds. -/

namespace Navier.Spatial

open scoped NNReal

noncomputable section

variable {domain : Domain}

def Grid.amountSlope (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) : ℝ :=
  (amounts (grid.next cell) - amounts cell) / grid.spacing

/-- Density is amount per unit length in the one-dimensional reconstruction. -/
def Grid.densitySlope (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) : ℝ :=
  (amounts (grid.next cell) / grid.spacing - amounts cell / grid.spacing) / grid.spacing

def Grid.faceTransfer (grid : Grid domain) (right left : ℝ≥0)
    (amounts : Fin grid.cells → ℝ) (cell : Fin grid.cells) : ℝ :=
  (right : ℝ) * amounts cell - (left : ℝ) * amounts (grid.next cell)

theorem Grid.face_error_le (grid : Grid domain) (actual ideal : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) :
    |actual cell - ideal cell| + |actual (grid.next cell) - ideal (grid.next cell)| ≤
      Endpoint.distance actual ideal := by
  have bound := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({cell, grid.next cell} : Finset (Fin grid.cells)) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => abs_nonneg (actual i - ideal i))
  simpa only [Finset.sum_pair (grid.next_ne cell).symm, Endpoint.distance] using bound

theorem Grid.amountSlope_error (grid : Grid domain) (actual ideal : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) :
    |grid.amountSlope actual cell - grid.amountSlope ideal cell| ≤
      Endpoint.distance actual ideal / grid.spacing := by
  have identity : (actual (grid.next cell) - actual cell) -
      (ideal (grid.next cell) - ideal cell) =
      (actual (grid.next cell) - ideal (grid.next cell)) - (actual cell - ideal cell) := by ring
  simp only [amountSlope, ← sub_div, abs_div, abs_of_pos grid.spacing_positive, identity]
  apply div_le_div_of_nonneg_right _ grid.spacing_positive.le
  exact (abs_sub _ _).trans (by simpa only [add_comm] using grid.face_error_le actual ideal cell)

theorem Grid.densitySlope_eq (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) :
    grid.densitySlope amounts cell = grid.amountSlope amounts cell / grid.spacing := by
  simp only [densitySlope, amountSlope, ← sub_div]

theorem Grid.densitySlope_error (grid : Grid domain) (actual ideal : Fin grid.cells → ℝ)
    (cell : Fin grid.cells) :
    |grid.densitySlope actual cell - grid.densitySlope ideal cell| ≤
      Endpoint.distance actual ideal / grid.spacing ^ 2 := by
  rw [grid.densitySlope_eq, grid.densitySlope_eq, ← sub_div, abs_div,
    abs_of_pos grid.spacing_positive]
  calc
    _ ≤ (Endpoint.distance actual ideal / grid.spacing) / grid.spacing :=
      div_le_div_of_nonneg_right (grid.amountSlope_error actual ideal cell) grid.spacing_positive.le
    _ = _ := by rw [div_div, pow_two]

theorem Grid.faceTransfer_error (grid : Grid domain) (right left : ℝ≥0)
    (actual ideal : Fin grid.cells → ℝ) (cell : Fin grid.cells) :
    |grid.faceTransfer right left actual cell - grid.faceTransfer right left ideal cell| ≤
      max (right : ℝ) (left : ℝ) * Endpoint.distance actual ideal := by
  have identity : grid.faceTransfer right left actual cell - grid.faceTransfer right left ideal cell =
      (right : ℝ) * (actual cell - ideal cell) -
        (left : ℝ) * (actual (grid.next cell) - ideal (grid.next cell)) := by
    dsimp [faceTransfer]
    ring
  rw [identity]
  calc
    _ ≤ |(right : ℝ) * (actual cell - ideal cell)| +
        |(left : ℝ) * (actual (grid.next cell) - ideal (grid.next cell))| := abs_sub _ _
    _ = (right : ℝ) * |actual cell - ideal cell| +
        (left : ℝ) * |actual (grid.next cell) - ideal (grid.next cell)| := by
      simp only [abs_mul, NNReal.abs_eq]
    _ ≤ max (right : ℝ) (left : ℝ) *
        (|actual cell - ideal cell| + |actual (grid.next cell) - ideal (grid.next cell)|) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid.face_error_le actual ideal cell)
      (right.property.trans (le_max_left _ _))

structure Grid.FaceBounds (grid : Grid domain) (actual ideal : Fin grid.cells → ℝ)
    (radius : ℝ) : Prop where
  amount : ∀ cell, |grid.amountSlope actual cell - grid.amountSlope ideal cell| ≤ radius / grid.spacing
  density : ∀ cell, |grid.densitySlope actual cell - grid.densitySlope ideal cell| ≤ radius / grid.spacing ^ 2
  transfer : ∀ right left cell,
    |grid.faceTransfer right left actual cell - grid.faceTransfer right left ideal cell| ≤
      max (right : ℝ) (left : ℝ) * radius

theorem Grid.face_bounds (grid : Grid domain) (actual ideal : Fin grid.cells → ℝ) :
    grid.FaceBounds actual ideal (Endpoint.distance actual ideal) :=
  ⟨grid.amountSlope_error actual ideal, grid.densitySlope_error actual ideal,
    fun right left => grid.faceTransfer_error right left actual ideal⟩

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.amountSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.amountSlope

/-- info: 'Navier.Spatial.Grid.densitySlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.densitySlope

/-- info: 'Navier.Spatial.Grid.faceTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.faceTransfer

/-- info: 'Navier.Spatial.Grid.face_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.face_error_le

/-- info: 'Navier.Spatial.Grid.amountSlope_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.amountSlope_error

/-- info: 'Navier.Spatial.Grid.densitySlope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.densitySlope_eq

/-- info: 'Navier.Spatial.Grid.densitySlope_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.densitySlope_error

/-- info: 'Navier.Spatial.Grid.faceTransfer_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.faceTransfer_error

/-- info: 'Navier.Spatial.Grid.FaceBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.FaceBounds

/-- info: 'Navier.Spatial.Grid.face_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.face_bounds
