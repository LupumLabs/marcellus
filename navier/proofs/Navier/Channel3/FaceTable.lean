import Navier.Channel3.FaceDecode
import Navier.Semantics.CartesianProjection

/-! The compact finite incidence is selected from proved successful actual
source decoder calls, with no default face and no periodic Y slots. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

namespace Navier.Channel3.FaceTable

noncomputable section

abbrev Cells (grid : ChannelLayout3) := Fin grid.cells.val
abbrev Faces (grid : ChannelLayout3) := Fin grid.faces.val

def wordOfFin (bound : Usize) (index : Fin bound.val) : Usize :=
  Usize.ofNatCore index.val (Nat.lt_trans index.isLt (UScalar.hBounds bound))

@[simp] theorem wordOfFin_val (bound : Usize) (index : Fin bound.val) :
    (wordOfFin bound index).val = index.val := by
  simp only [wordOfFin, Usize.ofNatCore, UScalar.ofNatCore_val_eq]

def decoded (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    ChannelFace3 := Classical.choose (face_spec grid admitted (wordOfFin grid.faces face)
      (by simpa only [wordOfFin_val] using face.isLt))

theorem decoded_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    ChannelLayout3.face grid (wordOfFin grid.faces face) = ok (some (decoded grid admitted face)) :=
  (Classical.choose_spec (face_spec grid admitted (wordOfFin grid.faces face)
    (by simpa only [wordOfFin_val] using face.isLt))).1

theorem decoded_bounds (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    FaceBounds grid (decoded grid admitted face) :=
  (Classical.choose_spec (face_spec grid admitted (wordOfFin grid.faces face)
    (by simpa only [wordOfFin_val] using face.isLt))).2

theorem decoded_eq_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (record : ChannelFace3)
    (source : ChannelLayout3.face grid (wordOfFin grid.faces face) = ok (some record)) :
    decoded grid admitted face = record := by
  exact Option.some.inj (Result.ok.inj ((decoded_source grid admitted face).symm.trans source))

def tail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Cells grid :=
  ⟨(decoded grid admitted face).tail.val, (decoded_bounds grid admitted face).tail_bound⟩

def head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Cells grid :=
  ⟨(decoded grid admitted face).head.val, (decoded_bounds grid admitted face).head_bound⟩

def axis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Axis3 :=
  (decoded grid admitted face).axis

/-- These are the actual decoded machine endpoint words, not unrelated labels. -/
theorem endpoint_words (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    wordOfFin grid.cells (tail grid admitted face) = (decoded grid admitted face).tail ∧
    wordOfFin grid.cells (head grid admitted face) = (decoded grid admitted face).head := by
  constructor <;> apply UScalar.eq_of_val_eq <;> simp only [wordOfFin_val, tail, head]

def model (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    Semantics.CartesianProjection.Model grid.cells.val grid.faces.val where
  tail := tail grid admitted
  head := head grid admitted
  inverseSpacing := fun face => c (axis grid admitted face)

theorem adjoint (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (u : Faces grid → ℝ) :
    (∑ cell, p cell * (model grid admitted c).divergence u cell) =
      -(∑ face, (model grid admitted c).gradient p face * u face) :=
  (model grid admitted c).pairing p u

theorem divergence_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    ∑ cell, (model grid admitted c).divergence u cell = 0 :=
  (model grid admitted c).divergence_total u

theorem gradient_constant (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (value : ℝ) :
    (model grid admitted c).gradient (fun _ => value) = fun _ => 0 :=
  (model grid admitted c).gradient_constant value

/-- Normal pressure differences use only interior cells. No homogeneous wall
pressure derivative is introduced by omission of the exterior velocity slots. -/
theorem normal_interior (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (normal : axis grid admitted face = .Y) :
    (tail grid admitted face).val / nx grid % ny grid < ny grid - 1 :=
  (decoded_bounds grid admitted face).normal_row normal

/-- The compact component label, determined by the actual source branch. -/
def componentAt (grid : ChannelLayout3) (slot : Nat) : Axis3 :=
  if slot < grid.cells.val then .X
  else if slot < grid.cells.val + grid.normal_faces.val then .Y else .Z

/-- Exact tail codec for each source component block. -/
def tailAt (grid : ChannelLayout3) (slot : Nat) : Nat :=
  if slot < grid.cells.val then slot
  else if slot < grid.cells.val + grid.normal_faces.val then
    (slot - grid.cells.val) % nx grid + nx grid *
      ((slot - grid.cells.val) / nx grid % (ny grid - 1) + ny grid *
        ((slot - grid.cells.val) / nx grid / (ny grid - 1)))
  else slot - grid.cells.val - grid.normal_faces.val

theorem block_description (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    axis grid admitted face = componentAt grid face.val ∧
      (tail grid admitted face).val = tailAt grid face.val := by
  by_cases x : face.val < grid.cells.val
  · obtain ⟨record, call, component, tail_word, _, _, _⟩ := face_x_spec grid admitted
      (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using x)
    have selected := decoded_eq_of_source grid admitted face record call
    simp only [axis, tail, selected, component, tail_word, wordOfFin_val,
      componentAt, tailAt, x, ↓reduceIte, and_self]
  · by_cases y : face.val < grid.cells.val + grid.normal_faces.val
    · obtain ⟨record, call, component, _, tail_value, _⟩ := face_y_spec grid admitted
        (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using Nat.le_of_not_gt x)
        (by simpa only [wordOfFin_val] using y)
      have selected := decoded_eq_of_source grid admitted face record call
      simpa only [axis, tail, selected, component, wordOfFin_val, componentAt, tailAt,
        x, y, ↓reduceIte, true_and] using tail_value
    · obtain ⟨record, call, component, tail_value, _, _, _⟩ := face_z_spec grid admitted
        (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using face.isLt)
        (by simpa only [wordOfFin_val] using Nat.le_of_not_gt y)
      have selected := decoded_eq_of_source grid admitted face record call
      simpa only [axis, tail, selected, component, wordOfFin_val, componentAt, tailAt,
        x, y, ↓reduceIte, true_and] using tail_value

/-- Pressure row differences follow the actual closed/periodic incidence. -/
theorem head_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    (head grid admitted face).val / nx grid % ny grid =
      (tail grid admitted face).val / nx grid % ny grid + (if (match axis grid admitted face with | .Y => true | _ => false) then 1 else 0) := by
  by_cases x : face.val < grid.cells.val
  · obtain ⟨record, call, component, _, row, _, _⟩ := face_x_spec grid admitted
      (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using x)
    have selected := decoded_eq_of_source grid admitted face record call
    simpa only [axis, head, tail, selected, component, Bool.false_eq_true, ↓reduceIte, add_zero] using row
  · by_cases y : face.val < grid.cells.val + grid.normal_faces.val
    · obtain ⟨record, call, component, head_value, _, bounds⟩ := face_y_spec grid admitted
        (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using Nat.le_of_not_gt x)
        (by simpa only [wordOfFin_val] using y)
      have selected := decoded_eq_of_source grid admitted face record call
      have row_bound := bounds.normal_row component
      have rows : 1 < ny grid := by omega
      have next : (record.tail.val / nx grid + 1) % ny grid = record.tail.val / nx grid % ny grid + 1 := by
        calc
          _ = ((record.tail.val / nx grid) % ny grid + 1 % ny grid) % ny grid := Nat.add_mod _ _ _
          _ = ((record.tail.val / nx grid) % ny grid + 1) % ny grid := by rw [Nat.mod_eq_of_lt rows]
          _ = _ := Nat.mod_eq_of_lt (by omega)
      simp only [axis, head, tail, selected, component, ↓reduceIte]
      rw [head_value, Nat.add_div_right _ (by have := admitted.nx_min; omega)]
      exact next
    · obtain ⟨record, call, component, _, row, _, _⟩ := face_z_spec grid admitted
        (wordOfFin grid.faces face) (by simpa only [wordOfFin_val] using face.isLt)
        (by simpa only [wordOfFin_val] using Nat.le_of_not_gt y)
      have selected := decoded_eq_of_source grid admitted face record call
      simpa only [axis, head, tail, selected, component, Bool.false_eq_true, ↓reduceIte, add_zero] using row

end
end Navier.Channel3.FaceTable
