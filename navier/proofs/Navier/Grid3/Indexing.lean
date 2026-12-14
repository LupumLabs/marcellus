import Navier.Grid3Source.Funs

/-!
Correspondence for the selected production `Layout3` indexing bodies. The integer
layout is an explicit admission premise: this file does not prove the Rust
constructor, geometry, floating arithmetic, FFTs, or complete accepted steps.
Every successful source call below includes the checked `usize` operations.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3

abbrev Triple := Std.Array Std.Usize 3#usize

def component (values : Triple) (index : Nat) : Std.Usize := values.val[index]!

def nx (grid : Layout3) : Nat := (component grid.shape 0).val
def ny (grid : Layout3) : Nat := (component grid.shape 1).val
def nz (grid : Layout3) : Nat := (component grid.shape 2).val

/-- The integer part of constructor admission, including its word-count bound. -/
structure AdmittedIntegerLayout (grid : Layout3) : Prop where
  nx_min : 3 ≤ nx grid
  ny_min : 3 ≤ ny grid
  nz_min : 3 ≤ nz grid
  cells_exact : grid.cells.val = nx grid * ny grid * nz grid
  faces_exact : grid.faces.val = 3 * grid.cells.val
  count_safe : 3 * (nx grid * ny grid * nz grid) ≤ Usize.max

/-- The count bound follows from the actual stored face word, rather than a
premise about the result of an indexing call. -/
theorem admitted_of_counts (grid : Layout3)
    (hx : 3 ≤ nx grid) (hy : 3 ≤ ny grid) (hz : 3 ≤ nz grid)
    (hc : grid.cells.val = nx grid * ny grid * nz grid)
    (hf : grid.faces.val = 3 * grid.cells.val) : AdmittedIntegerLayout grid := by
  refine ⟨hx, hy, hz, hc, hf, ?_⟩
  have bound : grid.faces.val ≤ Usize.max := by scalar_tac
  simpa only [hf, hc] using bound

/-- A concrete noncubic inhabitant of the admitted integer-layout predicate. -/
def noncubicLayout : Layout3 :=
  ⟨Std.Array.make 3#usize [3#usize, 4#usize, 5#usize], 60#usize, 180#usize⟩

theorem noncubic_layout_admitted : AdmittedIntegerLayout noncubicLayout := by
  apply admitted_of_counts
  all_goals norm_num [noncubicLayout, nx, ny, nz, component, Std.Array.make]

def CoordinatesInRange (grid : Layout3) (coordinates : Triple) : Prop :=
  (component coordinates 0).val < nx grid ∧
  (component coordinates 1).val < ny grid ∧
  (component coordinates 2).val < nz grid

def encode (grid : Layout3) (coordinates : Triple) : Nat :=
  (component coordinates 0).val + nx grid *
    ((component coordinates 1).val + ny grid * (component coordinates 2).val)

private theorem read_component (values : Triple) (index : Std.Usize)
    (inside : index.val < 3) :
    Std.Array.index_usize values index = ok (component values index.val) := by
  have within : index.val < values.val.length := by simpa using inside
  obtain ⟨word, read, same⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values index within)
  have value : word = component values index.val := by
    simp only [component, getElem!_pos values.val index.val within, same]
  simpa only [value] using read

private theorem triple_ext (left right : Triple)
    (same : ∀ index < 3, (component left index).val = (component right index).val) :
    left = right := by
  apply Subtype.ext
  apply List.ext_getElem (by simp)
  intro index hl hr
  apply UScalar.eq_of_val_eq
  have inside : index < 3 := by simpa using hl
  simpa only [component, getElem!_pos left.val index hl,
    getElem!_pos right.val index hr] using same index inside

private theorem nested_bound (sx sy sz x y z : Nat)
    (hx : x < sx) (hy : y < sy) (hz : z < sz) :
    y + sy * z < sy * sz ∧ x + sx * (y + sy * z) < sx * (sy * sz) := by
  have yz : y + sy * z < sy * sz := by
    calc
      y + sy * z < sy + sy * z := Nat.add_lt_add_right hy _
      _ = sy * (z + 1) := by ring
      _ ≤ sy * sz := Nat.mul_le_mul_left sy (by omega)
  refine ⟨yz, ?_⟩
  calc
    x + sx * (y + sy * z) < sx + sx * (y + sy * z) := Nat.add_lt_add_right hx _
    _ = sx * (y + sy * z + 1) := by ring
    _ ≤ sx * (sy * sz) := Nat.mul_le_mul_left sx (by omega)

theorem encode_in_range (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coordinates : Triple) (inside : CoordinatesInRange grid coordinates) :
    encode grid coordinates < grid.cells.val := by
  have bound := (nested_bound (nx grid) (ny grid) (nz grid)
    (component coordinates 0).val (component coordinates 1).val
    (component coordinates 2).val inside.1 inside.2.1 inside.2.2).2
  simpa only [encode, admitted.cells_exact, Nat.mul_assoc] using bound

/-- In-range encoding executes without overflow and returns the exact flat index. -/
theorem cell_index_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (coordinates : Triple) (inside : CoordinatesInRange grid coordinates) :
    ∃ cell : Std.Usize,
      Layout3.cell_index grid coordinates = ok (some cell) ∧
      cell.val = encode grid coordinates ∧ cell.val < grid.cells.val := by
  have bounded := encode_in_range grid admitted coordinates inside
  have cell_max : grid.cells.val ≤ Usize.max := by scalar_tac
  have yz_bound := (nested_bound (nx grid) (ny grid) (nz grid)
    (component coordinates 0).val (component coordinates 1).val
    (component coordinates 2).val inside.1 inside.2.1 inside.2.2).1
  have yz_cells : ny grid * nz grid ≤ grid.cells.val := by
    rw [admitted.cells_exact, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by have := admitted.nx_min; omega)
  obtain ⟨product, multiplied, product_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := component grid.shape 1) (y := component coordinates 2)
      (by change ny grid * (component coordinates 2).val ≤ Usize.max; omega))
  change product.val = ny grid * (component coordinates 2).val at product_value
  obtain ⟨yz, added_y, yz_value⟩ := spec_imp_exists
    (Usize.add_spec (x := component coordinates 1) (y := product)
      (by omega))
  change yz.val = (component coordinates 1).val + product.val at yz_value
  have full_bound : (component coordinates 0).val + nx grid * yz.val < grid.cells.val := by
    simpa only [encode, yz_value, product_value] using bounded
  obtain ⟨stride, multiplied_x, stride_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := component grid.shape 0) (y := yz)
      (by change nx grid * yz.val ≤ Usize.max; omega))
  change stride.val = nx grid * yz.val at stride_value
  obtain ⟨cell, added_x, cell_value⟩ := spec_imp_exists
    (Usize.add_spec (x := component coordinates 0) (y := stride)
      (by omega))
  change cell.val = (component coordinates 0).val + stride.val at cell_value
  have exact_value : cell.val = encode grid coordinates := by
    simp only [cell_value, stride_value, yz_value, product_value, encode]
  refine ⟨cell, ?_, exact_value, exact_value ▸ bounded⟩
  have hx : ¬component coordinates 0 ≥ component grid.shape 0 := by
    simpa only [nx, UScalar.le_equiv] using Nat.not_le.mpr inside.1
  have hy : ¬component coordinates 1 ≥ component grid.shape 1 := by
    simpa only [ny, UScalar.le_equiv] using Nat.not_le.mpr inside.2.1
  have hz : ¬component coordinates 2 ≥ component grid.shape 2 := by
    simpa only [nz, UScalar.le_equiv] using Nat.not_le.mpr inside.2.2
  simp only [Layout3.cell_index,
    read_component coordinates 0#usize (by simp),
    read_component coordinates 1#usize (by simp),
    read_component coordinates 2#usize (by simp),
    read_component grid.shape 0#usize (by simp),
    read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp),
    bind_tc_ok, UScalar.ofNatCore_val_eq, hx, hy, hz, ↓reduceIte,
    multiplied, added_y, multiplied_x, added_x]

/-- Every out-of-domain coordinate triple is rejected before arithmetic. -/
theorem cell_index_out_of_range (grid : Layout3) (coordinates : Triple)
    (outside : ¬CoordinatesInRange grid coordinates) :
    Layout3.cell_index grid coordinates = ok none := by
  simp only [Layout3.cell_index,
    read_component coordinates 0#usize (by simp),
    read_component coordinates 1#usize (by simp),
    read_component coordinates 2#usize (by simp),
    read_component grid.shape 0#usize (by simp),
    read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp), bind_tc_ok, UScalar.ofNatCore_val_eq]
  split <;> rename_i hx
  · rfl
  · split <;> rename_i hy
    · rfl
    · split <;> rename_i hz
      · rfl
      · have inside : CoordinatesInRange grid coordinates := by
          simpa only [CoordinatesInRange, nx, ny, nz, UScalar.le_equiv,
            Nat.not_le] using And.intro hx (And.intro hy hz)
        exact False.elim (outside inside)

theorem coordinates_out_of_range (grid : Layout3) (cell : Std.Usize)
    (outside : grid.cells.val ≤ cell.val) : Layout3.coordinates grid cell = ok none := by
  have ge : cell ≥ grid.cells := (UScalar.le_equiv _ _).mpr outside
  simp only [Layout3.coordinates, ge, ↓reduceIte]

/-- Decoding returns all three Euclidean digits, each inside its admitted axis. -/
theorem coordinates_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Std.Usize) (inside : cell.val < grid.cells.val) :
    ∃ coordinates : Triple,
      Layout3.coordinates grid cell = ok (some coordinates) ∧
      (component coordinates 0).val = cell.val % nx grid ∧
      (component coordinates 1).val = cell.val / nx grid % ny grid ∧
      (component coordinates 2).val = cell.val / nx grid / ny grid ∧
      CoordinatesInRange grid coordinates := by
  have px : 0 < nx grid := by have := admitted.nx_min; omega
  have py : 0 < ny grid := by have := admitted.ny_min; omega
  obtain ⟨yz, divided_x, yz_value⟩ := spec_imp_exists
    (Usize.div_spec (x := cell) (y := component grid.shape 0) (by change nx grid ≠ 0; omega))
  obtain ⟨x, remainder_x, x_value⟩ := spec_imp_exists
    (Usize.rem_spec (x := cell) (y := component grid.shape 0) (by change nx grid ≠ 0; omega))
  obtain ⟨y, remainder_y, y_value⟩ := spec_imp_exists
    (Usize.rem_spec (x := yz) (y := component grid.shape 1) (by change ny grid ≠ 0; omega))
  obtain ⟨z, divided_y, z_value⟩ := spec_imp_exists
    (Usize.div_spec (x := yz) (y := component grid.shape 1) (by change ny grid ≠ 0; omega))
  change yz.val = cell.val / nx grid at yz_value
  change x.val = cell.val % nx grid at x_value
  change y.val = yz.val % ny grid at y_value
  change z.val = yz.val / ny grid at z_value
  let coordinates : Triple := Std.Array.make 3#usize [x, y, z]
  have cx : (component coordinates 0).val = cell.val % nx grid := by
    simpa only [coordinates, component, Std.Array.make, List.getElem!_cons_zero] using x_value
  have cy : (component coordinates 1).val = cell.val / nx grid % ny grid := by
    simpa [coordinates, component, Std.Array.make, yz_value] using y_value
  have cz : (component coordinates 2).val = cell.val / nx grid / ny grid := by
    simpa [coordinates, component, Std.Array.make, yz_value] using z_value
  have yz_inside : cell.val / nx grid < ny grid * nz grid := by
    apply (Nat.div_lt_iff_lt_mul px).mpr
    simpa only [admitted.cells_exact, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using inside
  have z_inside : cell.val / nx grid / ny grid < nz grid :=
    (Nat.div_lt_iff_lt_mul py).mpr (by simpa only [Nat.mul_comm] using yz_inside)
  have in_range : CoordinatesInRange grid coordinates := by
    simp only [CoordinatesInRange, cx, cy, cz]
    exact ⟨Nat.mod_lt _ px, Nat.mod_lt _ py, z_inside⟩
  refine ⟨coordinates, ?_, cx, cy, cz, in_range⟩
  have lt : ¬cell ≥ grid.cells := by simpa only [UScalar.le_equiv] using Nat.not_le.mpr inside
  simp only [Layout3.coordinates, lt, ↓reduceIte,
    read_component grid.shape 0#usize (by simp),
    read_component grid.shape 1#usize (by simp), bind_tc_ok, UScalar.ofNatCore_val_eq,
    divided_x, remainder_x, remainder_y, divided_y, coordinates]

/-- Re-encoding the actual decoded triple returns the original cell word. -/
theorem coordinates_cell_index_roundtrip (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (cell : Std.Usize)
    (inside : cell.val < grid.cells.val) :
    ∃ coordinates : Triple,
      Layout3.coordinates grid cell = ok (some coordinates) ∧
      Layout3.cell_index grid coordinates = ok (some cell) ∧
      CoordinatesInRange grid coordinates := by
  obtain ⟨coordinates, decoded, cx, cy, cz, in_range⟩ :=
    coordinates_spec grid admitted cell inside
  obtain ⟨encoded, called, value, bounded⟩ := cell_index_spec grid admitted coordinates in_range
  have same : encoded = cell := by
    apply UScalar.eq_of_val_eq
    rw [value, encode, cx, cy, cz, Nat.mod_add_div, Nat.mod_add_div]
  exact ⟨coordinates, decoded, same ▸ called, in_range⟩

private theorem encode_decode (sx sy x y z : Nat) (px : 0 < sx) (py : 0 < sy)
    (hx : x < sx) (hy : y < sy) :
    (x + sx * (y + sy * z)) % sx = x ∧
    (x + sx * (y + sy * z)) / sx % sy = y ∧
    (x + sx * (y + sy * z)) / sx / sy = z := by
  simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, px, py,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]

/-- The actual encoding and decoding bodies are inverse on admitted triples. -/
theorem cell_index_coordinates_roundtrip (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (coordinates : Triple)
    (inside : CoordinatesInRange grid coordinates) :
    ∃ cell : Std.Usize,
      Layout3.cell_index grid coordinates = ok (some cell) ∧
      Layout3.coordinates grid cell = ok (some coordinates) ∧
      cell.val = encode grid coordinates ∧ cell.val < grid.cells.val := by
  obtain ⟨cell, encoded, value, bounded⟩ := cell_index_spec grid admitted coordinates inside
  obtain ⟨decoded, called, cx, cy, cz, in_range⟩ := coordinates_spec grid admitted cell bounded
  have digits := encode_decode (nx grid) (ny grid)
    (component coordinates 0).val (component coordinates 1).val
    (component coordinates 2).val (by have := admitted.nx_min; omega)
    (by have := admitted.ny_min; omega) inside.1 inside.2.1
  have same : decoded = coordinates := by
    apply triple_ext
    intro index within
    have choices : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases choices with rfl | rfl | rfl
    · rw [cx, value]; exact digits.1
    · rw [cy, value]; exact digits.2.1
    · rw [cz, value]; exact digits.2.2
  exact ⟨cell, encoded, same ▸ called, value, bounded⟩

def axisNumber : Axis3 → Nat
  | .X => 0
  | .Y => 1
  | .Z => 2

/-- The production axis order is exactly X, Y, Z. -/
theorem axis_index_spec (axis : Axis3) :
    ∃ index : Std.Usize, Axis3.index axis = ok index ∧
      index.val = axisNumber axis ∧ index.val < 3 := by
  cases axis
  · exact ⟨0#usize, rfl, rfl, by simp⟩
  · exact ⟨1#usize, rfl, rfl, by simp⟩
  · exact ⟨2#usize, rfl, rfl, by simp⟩

theorem face_index_out_of_range (grid : Layout3) (cell : Std.Usize) (axis : Axis3)
    (outside : grid.cells.val ≤ cell.val) : Layout3.face_index grid cell axis = ok none := by
  have lt : ¬cell < grid.cells := by simpa only [UScalar.lt_equiv] using Nat.not_lt.mpr outside
  simp only [Layout3.face_index, lt, ↓reduceIte]

/-- Component-major face indexing executes safely and stays below the face count. -/
theorem face_index_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Std.Usize) (axis : Axis3) (inside : cell.val < grid.cells.val) :
    ∃ face : Std.Usize, Layout3.face_index grid cell axis = ok (some face) ∧
      face.val = axisNumber axis * grid.cells.val + cell.val ∧ face.val < grid.faces.val := by
  obtain ⟨index, indexed, index_value, index_bound⟩ := axis_index_spec axis
  have face_bound : index.val * grid.cells.val + cell.val < grid.faces.val := by
    rw [admitted.faces_exact]
    have imax : index.val + 1 ≤ 3 := by omega
    calc
      index.val * grid.cells.val + cell.val < index.val * grid.cells.val + grid.cells.val :=
        Nat.add_lt_add_left inside _
      _ = (index.val + 1) * grid.cells.val := by ring
      _ ≤ 3 * grid.cells.val := Nat.mul_le_mul_right grid.cells.val imax
  have face_max : grid.faces.val ≤ Usize.max := by scalar_tac
  obtain ⟨stride, multiplied, stride_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := index) (y := grid.cells) (by omega))
  change stride.val = index.val * grid.cells.val at stride_value
  obtain ⟨face, added, face_value⟩ := spec_imp_exists
    (Usize.add_spec (x := stride) (y := cell) (by omega))
  change face.val = stride.val + cell.val at face_value
  refine ⟨face, ?_, by rw [face_value, stride_value, index_value], by omega⟩
  have lt : cell < grid.cells := (UScalar.lt_equiv _ _).mpr inside
  simp only [Layout3.face_index, lt, ↓reduceIte, indexed, bind_tc_ok, multiplied, added]

private theorem coordinates_in_range_iff (grid : Layout3) (coordinates : Triple) :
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

private theorem axis_count_positive (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (index : Nat) (inside : index < 3) : 0 < (component grid.shape index).val := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  rcases choices with rfl | rfl | rfl
  · have := admitted.nx_min; change 0 < nx grid; omega
  · have := admitted.ny_min; change 0 < ny grid; omega
  · have := admitted.nz_min; change 0 < nz grid; omega

private theorem component_set (coordinates : Triple) (index : Std.Usize) (word : Std.Usize)
    (position : Nat) (inside : position < 3) :
    component (Std.Array.set coordinates index word) position =
      if index.val = position then word else component coordinates position := by
  have before : position < coordinates.val.length := by simpa using inside
  have after : position < (Std.Array.set coordinates index word).val.length := by simpa using inside
  unfold component
  rw [getElem!_pos (Std.Array.set coordinates index word).val position after,
    getElem!_pos coordinates.val position before]
  simp only [Std.Array.set_val_eq, List.getElem_set]

/-- The coordinate-level meaning of one periodic step. -/
def periodicDigit (count current : Nat) (forward : Bool) : Nat :=
  if forward then
    if current + 1 = count then 0 else current + 1
  else
    if current = 0 then count - 1 else current - 1

private theorem periodic_digit_bound (count current : Nat) (positive : 0 < count)
    (inside : current < count) (forward : Bool) : periodicDigit count current forward < count := by
  cases forward <;> simp only [periodicDigit, Bool.false_eq_true, ↓reduceIte]
  · split <;> omega
  · split <;> omega

private theorem periodic_digit_reverse (count current : Nat) (positive : 0 < count)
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
private def checkedPeriodicDigit (current count : Std.Usize) (forward : Bool) : Result Std.Usize :=
  if forward then do
    let successor ← current + 1#usize
    if successor = count then ok 0#usize else current + 1#usize
  else
    if current = 0#usize then count - 1#usize else current - 1#usize

private theorem checked_periodic_digit_spec (current count : Std.Usize)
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

theorem neighbor_out_of_range (grid : Layout3) (cell : Std.Usize) (axis : Axis3) (forward : Bool)
    (outside : grid.cells.val ≤ cell.val) : Layout3.neighbor grid cell axis forward = ok none := by
  simp only [Layout3.neighbor, coordinates_out_of_range grid cell outside, bind_tc_ok]

def PeriodicUpdate (grid : Layout3) (before after : Triple) (axis : Axis3) (forward : Bool) : Prop :=
  ∀ position < 3, (component after position).val =
    if axisNumber axis = position then
      periodicDigit (component grid.shape (axisNumber axis)).val
        (component before (axisNumber axis)).val forward
    else (component before position).val

/-- The actual neighbor body decodes, changes exactly the selected periodic
coordinate, and re-encodes it without overflow or out-of-bounds access. -/
theorem neighbor_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Std.Usize) (axis : Axis3) (forward : Bool) (inside : cell.val < grid.cells.val) :
    ∃ before after : Triple, ∃ neighbor : Std.Usize,
      Layout3.coordinates grid cell = ok (some before) ∧ CoordinatesInRange grid before ∧
      Layout3.neighbor grid cell axis forward = ok (some neighbor) ∧
      Layout3.coordinates grid neighbor = ok (some after) ∧ CoordinatesInRange grid after ∧
      PeriodicUpdate grid before after axis forward ∧
      neighbor.val = encode grid after ∧ neighbor.val < grid.cells.val := by
  obtain ⟨before, decoded, _, _, _, before_inside⟩ := coordinates_spec grid admitted cell inside
  obtain ⟨index, indexed, index_value, index_bound⟩ := axis_index_spec axis
  have current_inside := (coordinates_in_range_iff grid before).mp before_inside index.val index_bound
  have count_positive := axis_count_positive grid admitted index.val index_bound
  obtain ⟨next, stepped, next_value, next_inside⟩ := checked_periodic_digit_spec
    (component before index.val) (component grid.shape index.val) count_positive current_inside forward
  let after : Triple := Std.Array.set before index next
  have updated : Std.Array.update before index next = ok after := by
    obtain ⟨output, called, same⟩ := spec_imp_exists
      (Std.Array.update_spec before index next (by simpa using index_bound))
    simpa only [same] using called
  have after_component (position : Nat) (bounded : position < 3) :
      (component after position).val =
        if index.val = position then next.val else (component before position).val := by
    dsimp only [after]
    rw [component_set before index next position bounded]
    split <;> rfl
  have after_inside : CoordinatesInRange grid after := by
    apply (coordinates_in_range_iff grid after).mpr
    intro position bounded
    rw [after_component position bounded]
    split <;> rename_i same
    · simpa only [same] using next_inside
    · exact (coordinates_in_range_iff grid before).mp before_inside position bounded
  have changed : PeriodicUpdate grid before after axis forward := by
    intro position bounded
    simpa only [index_value, next_value] using after_component position bounded
  obtain ⟨neighbor, encoded, neighbor_decoded, neighbor_value, neighbor_inside⟩ :=
    cell_index_coordinates_roundtrip grid admitted after after_inside
  have branch :
      (if forward then do
        let current ← Std.Array.index_usize before index
        let successor ← current + 1#usize
        let count ← Std.Array.index_usize grid.shape index
        let next ← if successor = count then ok 0#usize else current + 1#usize
        ok (grid, next)
      else do
        let current ← Std.Array.index_usize before index
        if current = 0#usize then do
          let count ← Std.Array.index_usize grid.shape index
          let next ← count - 1#usize
          ok (grid, next)
        else do
          let next ← current - 1#usize
          ok (grid, next)) = ok (grid, next) := by
    have lifted : (do
        let digit ← checkedPeriodicDigit (component before index.val)
          (component grid.shape index.val) forward
        ok (grid, digit)) = ok (grid, next) := by
      rw [stepped, bind_tc_ok]
    cases forward
    · simp only [Bool.false_eq_true, ↓reduceIte,
        read_component before index index_bound, read_component grid.shape index index_bound, bind_tc_ok]
      simp only [checkedPeriodicDigit, Bool.false_eq_true, ↓reduceIte] at lifted
      split <;> rename_i zero
      · simpa only [zero, ↓reduceIte] using lifted
      · simpa only [zero, ↓reduceIte] using lifted
    · simp only [↓reduceIte, read_component before index index_bound,
        read_component grid.shape index index_bound, bind_tc_ok]
      simpa only [checkedPeriodicDigit, ↓reduceIte, bind_assoc_eq] using lifted
  refine ⟨before, after, neighbor, decoded, before_inside, ?_, neighbor_decoded,
    after_inside, changed, neighbor_value, neighbor_inside⟩
  simp only [Layout3.neighbor, decoded, bind_tc_ok, indexed, branch, uncurry_apply_pair]
  rw [updated, bind_tc_ok]
  exact encoded

private theorem periodic_update_reverse (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (before after returned : Triple) (axis : Axis3) (forward : Bool)
    (inside : CoordinatesInRange grid before)
    (first : PeriodicUpdate grid before after axis forward)
    (second : PeriodicUpdate grid after returned axis (!forward)) : returned = before := by
  have axis_inside : axisNumber axis < 3 := by cases axis <;> decide
  have positive := axis_count_positive grid admitted (axisNumber axis) axis_inside
  have current_inside := (coordinates_in_range_iff grid before).mp inside (axisNumber axis) axis_inside
  apply triple_ext
  intro position bounded
  have second_at := second position bounded
  by_cases selected : axisNumber axis = position
  · rw [if_pos selected] at second_at
    have first_at := first (axisNumber axis) axis_inside
    rw [if_pos rfl] at first_at
    rw [first_at, periodic_digit_reverse _ _ positive current_inside forward] at second_at
    simpa only [selected] using second_at
  · have first_at := first position bounded
    simp only [if_neg selected] at first_at second_at
    exact second_at.trans first_at

private theorem coordinates_unique (grid : Layout3) (cell : Std.Usize) (left right : Triple)
    (first : Layout3.coordinates grid cell = ok (some left))
    (second : Layout3.coordinates grid cell = ok (some right)) : left = right := by
  rw [first] at second
  exact Option.some.inj (Result.ok.inj second)

/-- Forward followed by backward, or backward followed by forward, returns
the identical original cell word through the actual two neighbor calls. -/
theorem neighbor_reverse_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Std.Usize) (axis : Axis3) (forward : Bool) (inside : cell.val < grid.cells.val) :
    ∃ neighbor : Std.Usize,
      Layout3.neighbor grid cell axis forward = ok (some neighbor) ∧
      Layout3.neighbor grid neighbor axis (!forward) = ok (some cell) ∧
      neighbor.val < grid.cells.val := by
  obtain ⟨before, after, neighbor, decoded, before_inside, first_call, neighbor_decoded,
    after_inside, first_change, _, neighbor_inside⟩ := neighbor_spec grid admitted cell axis forward inside
  obtain ⟨again, returned, final, again_decoded, again_inside, second_call, final_decoded,
    returned_inside, second_change, final_value, final_inside⟩ :=
      neighbor_spec grid admitted neighbor axis (!forward) neighbor_inside
  have again_same : again = after := coordinates_unique grid neighbor again after again_decoded neighbor_decoded
  subst again
  have returned_same : returned = before :=
    periodic_update_reverse grid admitted before after returned axis forward before_inside first_change second_change
  subst returned
  obtain ⟨digits, digits_decoded, cx, cy, cz, _⟩ := coordinates_spec grid admitted cell inside
  have digits_same : digits = before := coordinates_unique grid cell digits before digits_decoded decoded
  subst digits
  have original_value : encode grid before = cell.val := by
    rw [encode, cx, cy, cz, Nat.mod_add_div, Nat.mod_add_div]
  have final_same : final = cell := UScalar.eq_of_val_eq (final_value.trans original_value)
  exact ⟨neighbor, first_call, final_same ▸ second_call, neighbor_inside⟩

/-- info: 'Navier.Grid3.cell_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.cell_index_spec
/-- info: 'Navier.Grid3.coordinates_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.coordinates_spec
/-- info: 'Navier.Grid3.cell_index_coordinates_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.cell_index_coordinates_roundtrip
/-- info: 'Navier.Grid3.face_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.face_index_spec
/-- info: 'Navier.Grid3.neighbor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.neighbor_spec
/-- info: 'Navier.Grid3.neighbor_reverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.neighbor_reverse_spec
/-- info: 'Navier.Grid3.noncubic_layout_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.noncubic_layout_admitted
/-- info: 'Navier.Grid3.axis_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.axis_index_spec
/-- info: 'Navier.Grid3.cell_index_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.cell_index_out_of_range
/-- info: 'Navier.Grid3.coordinates_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.coordinates_out_of_range
/-- info: 'Navier.Grid3.face_index_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.face_index_out_of_range
/-- info: 'Navier.Grid3.neighbor_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.neighbor_out_of_range
/-- info: 'Navier.Grid3.coordinates_cell_index_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.coordinates_cell_index_roundtrip
/-- info: 'Navier.Grid3.admitted_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.admitted_of_counts
/-- info: 'Navier.Grid3.encode_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.encode_in_range

end Navier.Grid3
