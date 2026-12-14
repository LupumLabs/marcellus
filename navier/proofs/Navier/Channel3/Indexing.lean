import Navier.Grid3Source.Funs

/-!
Correspondence for the freshly emitted compact-channel cell codec. The
constructor is discharged separately; ny=1 remains admitted. Floating geometry,
native arithmetic and accepted numerical steps remain separate.
Every successful source call below includes the checked `usize` operations.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

abbrev Triple := Std.Array Std.Usize 3#usize

def component (values : Triple) (index : Nat) : Std.Usize := values.val[index]!

def nx (grid : ChannelLayout3) : Nat := (component grid.shape 0).val
def ny (grid : ChannelLayout3) : Nat := (component grid.shape 1).val
def nz (grid : ChannelLayout3) : Nat := (component grid.shape 2).val

/-- The integer part of constructor admission, including its word-count bound. -/
structure AdmittedIntegerLayout (grid : ChannelLayout3) : Prop where
  nx_min : 3 ≤ nx grid
  ny_min : 1 ≤ ny grid
  nz_min : 3 ≤ nz grid
  cells_exact : grid.cells.val = nx grid * ny grid * nz grid
  normal_exact : grid.normal_faces.val = nx grid * (ny grid - 1) * nz grid
  faces_exact : grid.faces.val = grid.cells.val + grid.normal_faces.val + grid.cells.val

/-- Stored words supply the actual compact count bound. -/
theorem admitted_of_counts (grid : ChannelLayout3)
    (hx : 3 ≤ nx grid) (hy : 1 ≤ ny grid) (hz : 3 ≤ nz grid)
    (hc : grid.cells.val = nx grid * ny grid * nz grid)
    (hv : grid.normal_faces.val = nx grid * (ny grid - 1) * nz grid)
    (hf : grid.faces.val = grid.cells.val + grid.normal_faces.val + grid.cells.val) :
    AdmittedIntegerLayout grid := ⟨hx, hy, hz, hc, hv, hf⟩

/-- The genuine noncubic compact channel; no exterior-normal slots. -/
def noncubicLayout : ChannelLayout3 :=
  ⟨Std.Array.make 3#usize [3#usize, 4#usize, 5#usize], 60#usize, 45#usize, 165#usize⟩

theorem noncubic_layout_admitted : AdmittedIntegerLayout noncubicLayout := by
  apply admitted_of_counts
  all_goals norm_num [noncubicLayout, nx, ny, nz, component, Std.Array.make]

def CoordinatesInRange (grid : ChannelLayout3) (coordinates : Triple) : Prop :=
  (component coordinates 0).val < nx grid ∧
  (component coordinates 1).val < ny grid ∧
  (component coordinates 2).val < nz grid

def encode (grid : ChannelLayout3) (coordinates : Triple) : Nat :=
  (component coordinates 0).val + nx grid *
    ((component coordinates 1).val + ny grid * (component coordinates 2).val)

theorem read_component (values : Triple) (index : Std.Usize)
    (inside : index.val < 3) :
    Std.Array.index_usize values index = ok (component values index.val) := by
  have within : index.val < values.val.length := by simpa using inside
  obtain ⟨word, read, same⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values index within)
  have value : word = component values index.val := by
    simp only [component, getElem!_pos values.val index.val within, same]
  simpa only [value] using read

theorem triple_ext (left right : Triple)
    (same : ∀ index < 3, (component left index).val = (component right index).val) :
    left = right := by
  apply Subtype.ext
  apply List.ext_getElem (by simp)
  intro index hl hr
  apply UScalar.eq_of_val_eq
  have inside : index < 3 := by simpa using hl
  simpa only [component, getElem!_pos left.val index hl,
    getElem!_pos right.val index hr] using same index inside

theorem nested_bound (sx sy sz x y z : Nat)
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

theorem encode_in_range (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (coordinates : Triple) (inside : CoordinatesInRange grid coordinates) :
    encode grid coordinates < grid.cells.val := by
  have bound := (nested_bound (nx grid) (ny grid) (nz grid)
    (component coordinates 0).val (component coordinates 1).val
    (component coordinates 2).val inside.1 inside.2.1 inside.2.2).2
  simpa only [encode, admitted.cells_exact, Nat.mul_assoc] using bound

/-- In-range encoding executes without overflow and returns the exact flat index. -/
theorem cell_index_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (coordinates : Triple) (inside : CoordinatesInRange grid coordinates) :
    ∃ cell : Std.Usize,
      ChannelLayout3.cell_index grid coordinates = ok (some cell) ∧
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
  simp only [ChannelLayout3.cell_index,
    read_component coordinates 0#usize (by simp),
    read_component coordinates 1#usize (by simp),
    read_component coordinates 2#usize (by simp),
    read_component grid.shape 0#usize (by simp),
    read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp),
    bind_tc_ok, UScalar.ofNatCore_val_eq, hx, hy, hz, ↓reduceIte,
    multiplied, added_y, multiplied_x, added_x]

/-- Every out-of-domain coordinate triple is rejected before arithmetic. -/
theorem cell_index_out_of_range (grid : ChannelLayout3) (coordinates : Triple)
    (outside : ¬CoordinatesInRange grid coordinates) :
    ChannelLayout3.cell_index grid coordinates = ok none := by
  simp only [ChannelLayout3.cell_index,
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

theorem coordinates_out_of_range (grid : ChannelLayout3) (cell : Std.Usize)
    (outside : grid.cells.val ≤ cell.val) : ChannelLayout3.coordinates grid cell = ok none := by
  have ge : cell ≥ grid.cells := (UScalar.le_equiv _ _).mpr outside
  simp only [ChannelLayout3.coordinates, ge, ↓reduceIte]

/-- Decoding returns all three Euclidean digits, each inside its admitted axis. -/
theorem coordinates_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Std.Usize) (inside : cell.val < grid.cells.val) :
    ∃ coordinates : Triple,
      ChannelLayout3.coordinates grid cell = ok (some coordinates) ∧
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
  simp only [ChannelLayout3.coordinates, lt, ↓reduceIte,
    read_component grid.shape 0#usize (by simp),
    read_component grid.shape 1#usize (by simp), bind_tc_ok, UScalar.ofNatCore_val_eq,
    divided_x, remainder_x, remainder_y, divided_y, coordinates]

/-- Re-encoding the actual decoded triple returns the original cell word. -/
theorem coordinates_cell_index_roundtrip (grid : ChannelLayout3)
    (admitted : AdmittedIntegerLayout grid) (cell : Std.Usize)
    (inside : cell.val < grid.cells.val) :
    ∃ coordinates : Triple,
      ChannelLayout3.coordinates grid cell = ok (some coordinates) ∧
      ChannelLayout3.cell_index grid coordinates = ok (some cell) ∧
      CoordinatesInRange grid coordinates := by
  obtain ⟨coordinates, decoded, cx, cy, cz, in_range⟩ :=
    coordinates_spec grid admitted cell inside
  obtain ⟨encoded, called, value, bounded⟩ := cell_index_spec grid admitted coordinates in_range
  have same : encoded = cell := by
    apply UScalar.eq_of_val_eq
    rw [value, encode, cx, cy, cz, Nat.mod_add_div, Nat.mod_add_div]
  exact ⟨coordinates, decoded, same ▸ called, in_range⟩

theorem encode_decode (sx sy x y z : Nat) (px : 0 < sx) (py : 0 < sy)
    (hx : x < sx) (hy : y < sy) :
    (x + sx * (y + sy * z)) % sx = x ∧
    (x + sx * (y + sy * z)) / sx % sy = y ∧
    (x + sx * (y + sy * z)) / sx / sy = z := by
  simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, px, py,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]

/-- The actual encoding and decoding bodies are inverse on admitted triples. -/
theorem cell_index_coordinates_roundtrip (grid : ChannelLayout3)
    (admitted : AdmittedIntegerLayout grid) (coordinates : Triple)
    (inside : CoordinatesInRange grid coordinates) :
    ∃ cell : Std.Usize,
      ChannelLayout3.cell_index grid coordinates = ok (some cell) ∧
      ChannelLayout3.coordinates grid cell = ok (some coordinates) ∧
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

end Navier.Channel3
