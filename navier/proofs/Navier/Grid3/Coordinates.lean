import Navier.Grid3.FaceTable
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
Product coordinates for the admitted source cell domain. Encoding, decoding and
forward rotations are connected to successful extracted `Layout3` calls.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open Finset

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.Coordinates

open FaceTable

noncomputable section

abbrev Product (grid : Layout3) := Fin (nx grid) × (Fin (ny grid) × Fin (nz grid))

def triple (grid : Layout3) (coords : Product grid) : Triple :=
  Std.Array.make 3#usize [wordOfFin (component grid.shape 0) coords.1,
    wordOfFin (component grid.shape 1) coords.2.1,
    wordOfFin (component grid.shape 2) coords.2.2]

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

theorem triple_components (grid : Layout3) (coords : Product grid) :
    (component (triple grid coords) 0).val = coords.1.val ∧
      (component (triple grid coords) 1).val = coords.2.1.val ∧
      (component (triple grid coords) 2).val = coords.2.2.val := by
  simp [triple, component, Std.Array.make, wordOfFin_val]

private theorem triple_x (grid : Layout3) (coords : Product grid) :
    (component (triple grid coords) 0).val = coords.1.val := (triple_components grid coords).1

private theorem triple_y (grid : Layout3) (coords : Product grid) :
    (component (triple grid coords) 1).val = coords.2.1.val := (triple_components grid coords).2.1

private theorem triple_z (grid : Layout3) (coords : Product grid) :
    (component (triple grid coords) 2).val = coords.2.2.val := (triple_components grid coords).2.2

theorem triple_injective (grid : Layout3) : Function.Injective (triple grid) := by
  intro left right same
  have x := congrArg (fun words => (component words 0).val) same
  have y := congrArg (fun words => (component words 1).val) same
  have z := congrArg (fun words => (component words 2).val) same
  rw [(triple_components grid left).1, (triple_components grid right).1] at x
  rw [(triple_components grid left).2.1, (triple_components grid right).2.1] at y
  rw [(triple_components grid left).2.2, (triple_components grid right).2.2] at z
  exact Prod.ext (Fin.ext x) (Prod.ext (Fin.ext y) (Fin.ext z))

theorem triple_in_range (grid : Layout3) (coords : Product grid) :
    CoordinatesInRange grid (triple grid coords) := by
  simp only [CoordinatesInRange, (triple_components grid coords).1,
    (triple_components grid coords).2.1, (triple_components grid coords).2.2]
  exact ⟨coords.1.isLt, coords.2.1.isLt, coords.2.2.isLt⟩

def flatten (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coords : Product grid) : Cells grid :=
  ⟨Navier.Grid3.encode grid (triple grid coords),
    encode_in_range grid admitted (triple grid coords) (triple_in_range grid coords)⟩

theorem flatten_val (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coords : Product grid) :
    (flatten grid admitted coords).val = coords.1.val + nx grid *
      (coords.2.1.val + ny grid * coords.2.2.val) := by
  simp only [flatten, Navier.Grid3.encode, (triple_components grid coords).1,
    (triple_components grid coords).2.1, (triple_components grid coords).2.2]

theorem flatten_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coords : Product grid) :
    Layout3.cell_index grid (triple grid coords) =
      ok (some (wordOfFin grid.cells (flatten grid admitted coords))) := by
  obtain ⟨word, called, value, _⟩ := cell_index_spec grid admitted
    (triple grid coords) (triple_in_range grid coords)
  have same : word = wordOfFin grid.cells (flatten grid admitted coords) := by
    apply UScalar.eq_of_val_eq
    simpa only [wordOfFin_val, flatten] using value
  simpa only [same] using called

theorem flatten_decoder_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coords : Product grid) :
    Layout3.coordinates grid (wordOfFin grid.cells (flatten grid admitted coords)) =
      ok (some (triple grid coords)) := by
  obtain ⟨word, encoded, decoded, _, _⟩ := cell_index_coordinates_roundtrip grid admitted
    (triple grid coords) (triple_in_range grid coords)
  have same : word = wordOfFin grid.cells (flatten grid admitted coords) :=
    Option.some.inj (Result.ok.inj (encoded.symm.trans (flatten_source grid admitted coords)))
  simpa only [same] using decoded

private theorem decode_exists (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) :
    ∃ coords : Product grid, Layout3.coordinates grid (wordOfFin grid.cells cell) =
      ok (some (triple grid coords)) := by
  obtain ⟨words, called, _, _, _, inside⟩ := coordinates_spec grid admitted
    (wordOfFin grid.cells cell) (by simpa only [wordOfFin_val] using cell.isLt)
  let coords : Product grid := (⟨(component words 0).val, inside.1⟩,
    ⟨(component words 1).val, inside.2.1⟩, ⟨(component words 2).val, inside.2.2⟩)
  have same : triple grid coords = words := by
    apply triple_ext
    intro position bounded
    have choices : position = 0 ∨ position = 1 ∨ position = 2 := by omega
    rcases choices with rfl | rfl | rfl
    · exact (triple_components grid coords).1
    · exact (triple_components grid coords).2.1
    · exact (triple_components grid coords).2.2
  exact ⟨coords, by simpa only [same] using called⟩

/-- Chosen from a proved successful actual decoder call, with no fallback. -/
def decode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) : Product grid := Classical.choose (decode_exists grid admitted cell)

theorem decode_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) :
    Layout3.coordinates grid (wordOfFin grid.cells cell) =
      ok (some (triple grid (decode grid admitted cell))) :=
  Classical.choose_spec (decode_exists grid admitted cell)

theorem decode_flatten (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coords : Product grid) : decode grid admitted (flatten grid admitted coords) = coords := by
  apply triple_injective grid
  exact Option.some.inj (Result.ok.inj ((decode_source grid admitted
    (flatten grid admitted coords)).symm.trans (flatten_decoder_source grid admitted coords)))

theorem flatten_decode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) : flatten grid admitted (decode grid admitted cell) = cell := by
  obtain ⟨words, decoded, encoded, _⟩ := coordinates_cell_index_roundtrip grid admitted
    (wordOfFin grid.cells cell) (by simpa only [wordOfFin_val] using cell.isLt)
  have same : words = triple grid (decode grid admitted cell) :=
    Option.some.inj (Result.ok.inj (decoded.symm.trans (decode_source grid admitted cell)))
  rw [same] at encoded
  have words_same := Option.some.inj (Result.ok.inj
    ((flatten_source grid admitted (decode grid admitted cell)).symm.trans encoded))
  apply Fin.ext
  simpa only [wordOfFin_val] using congrArg UScalar.val words_same

def equivalence (grid : Layout3) (admitted : AdmittedIntegerLayout grid) :
    Cells grid ≃ Product grid where
  toFun := decode grid admitted
  invFun := flatten grid admitted
  left_inv := flatten_decode grid admitted
  right_inv := decode_flatten grid admitted

def next (grid : Layout3) (axis : Axis3) (coords : Product grid) : Product grid :=
  match axis with
  | .X => (finRotate (nx grid) coords.1, coords.2)
  | .Y => (coords.1, finRotate (ny grid) coords.2.1, coords.2.2)
  | .Z => (coords.1, coords.2.1, finRotate (nz grid) coords.2.2)

private theorem rotate_val {count : ℕ} (i : Fin count) :
    (finRotate count i).val = periodicDigit count i.val true := by
  have positive : 0 < count := Nat.zero_lt_of_lt i.isLt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [coe_finRotate]
  simp only [periodicDigit, ↓reduceIte]
  have same : i = Fin.last n ↔ i.val + 1 = n + 1 := by
    constructor
    · intro h; subst i; simp
    · intro h; apply Fin.ext; simp only [Fin.val_last]; omega
  simp only [same]

private theorem next_periodic_update (grid : Layout3) (axis : Axis3) (coords : Product grid) :
    PeriodicUpdate grid (triple grid coords) (triple grid (next grid axis coords)) axis true := by
  intro position bounded
  have choices : position = 0 ∨ position = 1 ∨ position = 2 := by omega
  rcases choices with rfl | rfl | rfl <;> cases axis <;>
    simp only [axisNumber, next, triple_x, triple_y, triple_z,
      Nat.reduceEqDiff, ↓reduceIte]
  all_goals exact rotate_val _

theorem neighbor_flatten (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (coords : Product grid) :
    neighbor grid admitted axis true (flatten grid admitted coords) =
      flatten grid admitted (next grid axis coords) := by
  obtain ⟨before, after, word, decoded, _, called, _, _, changed, value, _⟩ :=
    neighbor_spec grid admitted (wordOfFin grid.cells (flatten grid admitted coords)) axis true
      (by simpa only [wordOfFin_val] using (flatten grid admitted coords).isLt)
  have before_same : before = triple grid coords := Option.some.inj (Result.ok.inj
    (decoded.symm.trans (flatten_decoder_source grid admitted coords)))
  rw [before_same] at changed
  have after_same : after = triple grid (next grid axis coords) := by
    apply triple_ext
    intro position inside
    exact (changed position inside).trans ((next_periodic_update grid axis coords position inside).symm)
  have selected : word = wordOfFin grid.cells
      (neighbor grid admitted axis true (flatten grid admitted coords)) :=
    Option.some.inj (Result.ok.inj (called.symm.trans
      (neighbor_source grid admitted axis true (flatten grid admitted coords))))
  rw [selected, wordOfFin_val, after_same] at value
  exact Fin.ext value

theorem cell_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (f : Cells grid → ℝ) :
    ∑ cell, f cell = ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
      f (flatten grid admitted (x, y, z)) := by
  have same := (Equiv.sum_comp (equivalence grid admitted).symm f).symm
  change (∑ cell, f cell) = ∑ coords : Product grid, f (flatten grid admitted coords) at same
  simpa only [Fintype.sum_prod_type] using same

end
end Navier.Grid3.Coordinates

/-- info: 'Navier.Grid3.Coordinates.flatten_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.flatten_source

/-- info: 'Navier.Grid3.Coordinates.flatten_decoder_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.flatten_decoder_source

/-- info: 'Navier.Grid3.Coordinates.decode_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.decode_source

/-- info: 'Navier.Grid3.Coordinates.decode_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.decode_flatten

/-- info: 'Navier.Grid3.Coordinates.flatten_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.flatten_decode

/-- info: 'Navier.Grid3.Coordinates.neighbor_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.neighbor_flatten

/-- info: 'Navier.Grid3.Coordinates.cell_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.Coordinates.cell_sum
