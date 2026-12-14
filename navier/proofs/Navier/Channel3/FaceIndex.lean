import Navier.Channel3.Admission
import Navier.Channel3.SourceBridge

/-! Actual compact face-index calls. The upper exterior Y face is absent;
X and Z retain their separate full-cell blocks. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

/-- Arithmetic fact used at both wall and periodic successor decisions. -/
theorem successor_spec (word bound : Usize) (inside : word.val < bound.val) :
    ∃ next : Usize, word + 1#usize = ok next ∧ next.val = word.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists
    (Usize.add_spec (x := word) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, by simpa only [UScalar.ofNatCore_val_eq] using value⟩

theorem face_index_out_of_range (grid : ChannelLayout3) (tail : Usize)
    (outside : grid.cells.val ≤ tail.val) (axis : Axis3) :
    ChannelLayout3.face_index grid tail axis = ok none := by
  simp only [ChannelLayout3.face_index, coordinates_out_of_range grid tail outside, bind_tc_ok]

theorem face_index_x (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val) :
    ChannelLayout3.face_index grid tail .X = ok (some tail) := by
  obtain ⟨c, called, _, _, _, _⟩ := coordinates_spec grid admitted tail inside
  simp only [ChannelLayout3.face_index, called, bind_tc_ok, UScalar.ofNatCore_val_eq,
    read_component c 0#usize (by simp), read_component c 1#usize (by simp),
    read_component c 2#usize (by simp)]

theorem face_index_z (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val) :
    ∃ face : Usize, ChannelLayout3.face_index grid tail .Z = ok (some face) ∧
      face.val = grid.cells.val + grid.normal_faces.val + tail.val ∧
      face.val < grid.faces.val := by
  have count_max : grid.faces.val ≤ Usize.max := by scalar_tac
  have bound : grid.cells.val + grid.normal_faces.val + tail.val < grid.faces.val := by
    rw [admitted.faces_exact]; omega
  obtain ⟨offset, added, hv⟩ := spec_imp_exists
    (Usize.add_spec (x := grid.cells) (y := grid.normal_faces) (by omega))
  obtain ⟨face, added_tail, fv⟩ := spec_imp_exists
    (Usize.add_spec (x := offset) (y := tail) (by omega))
  obtain ⟨c, called, _, _, _, _⟩ := coordinates_spec grid admitted tail inside
  refine ⟨face, ?_, by omega, by omega⟩
  simp only [ChannelLayout3.face_index, called, bind_tc_ok, UScalar.ofNatCore_val_eq,
    read_component c 0#usize (by simp), read_component c 1#usize (by simp),
    read_component c 2#usize (by simp), added, added_tail]

/-- The actual Y call's absent-face decision is exactly the upper tail row. -/
theorem face_index_y_upper (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val)
    (upper : tail.val / nx grid % ny grid + 1 = ny grid) :
    ChannelLayout3.face_index grid tail .Y = ok none := by
  obtain ⟨c, called, _, cy, _, range⟩ := coordinates_spec grid admitted tail inside
  obtain ⟨next, added, nv⟩ := successor_spec (component c 1) (component grid.shape 1) range.2.1
  have same : next = component grid.shape 1 := by
    apply UScalar.eq_of_val_eq
    change next.val = ny grid
    omega
  simp only [ChannelLayout3.face_index, called, bind_tc_ok, UScalar.ofNatCore_val_eq,
    read_component c 0#usize (by simp), read_component c 1#usize (by simp),
    read_component c 2#usize (by simp), added,
    read_component grid.shape 1#usize (by simp), same, ↓reduceIte]

/-- Interior Y packing uses ny-1 rows, with every checked intermediate bounded. -/
theorem face_index_y_interior (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val)
    (interior : tail.val / nx grid % ny grid + 1 < ny grid) :
    ∃ face : Usize, ChannelLayout3.face_index grid tail .Y = ok (some face) ∧
      face.val = grid.cells.val + tail.val % nx grid + nx grid *
        (tail.val / nx grid % ny grid + (ny grid - 1) * (tail.val / nx grid / ny grid)) ∧
      grid.cells.val ≤ face.val ∧ face.val < grid.cells.val + grid.normal_faces.val := by
  obtain ⟨c, called, cx, cy, cz, range⟩ := coordinates_spec grid admitted tail inside
  have normal_bound := (nested_bound (nx grid) (ny grid - 1) (nz grid)
    (component c 0).val (component c 1).val (component c 2).val
    range.1 (by omega) range.2.2)
  rw [← Nat.mul_assoc, ← admitted.normal_exact] at normal_bound
  have faces_max : grid.faces.val ≤ Usize.max := by scalar_tac
  have total_bound : grid.cells.val + (component c 0).val + nx grid *
      ((component c 1).val + (ny grid - 1) * (component c 2).val) <
      grid.cells.val + grid.normal_faces.val := by omega
  have counts_safe : grid.cells.val + grid.normal_faces.val ≤ Usize.max := by
    have := admitted.faces_exact; omega
  obtain ⟨next, added_next, nv⟩ := successor_spec (component c 1) (component grid.shape 1) range.2.1
  have different : next ≠ component grid.shape 1 := by
    intro same; have := congrArg UScalar.val same; change next.val = ny grid at this; omega
  obtain ⟨offset, added_offset, ov⟩ := spec_imp_exists
    (Usize.add_spec (x := grid.cells) (y := component c 0) (by omega))
  obtain ⟨rows, sub_rows, rv⟩ := spec_imp_exists
    (Usize.sub_spec (x := component grid.shape 1) (y := 1#usize)
      (by change (1 : Nat) ≤ ny grid; exact admitted.ny_min))
  have rows_val : rows.val = ny grid - 1 := by simpa only [UScalar.ofNatCore_val_eq, ny] using rv.1
  have yz_safe : (component c 1).val + (ny grid - 1) * (component c 2).val < grid.normal_faces.val := by
    have le := Nat.le_mul_of_pos_left ((component c 1).val + (ny grid - 1) * (component c 2).val)
      (by have := admitted.nx_min; omega : 0 < nx grid)
    omega
  obtain ⟨product, mul_rows, pv⟩ := spec_imp_exists
    (Usize.mul_spec (x := rows) (y := component c 2) (by rw [rows_val]; omega))
  obtain ⟨yz, add_y, yv⟩ := spec_imp_exists
    (Usize.add_spec (x := component c 1) (y := product) (by rw [pv, rows_val]; omega))
  obtain ⟨stride, mul_x, sv⟩ := spec_imp_exists
    (Usize.mul_spec (x := component grid.shape 0) (y := yz)
      (by change nx grid * yz.val ≤ Usize.max; rw [yv, pv, rows_val]; omega))
  change stride.val = nx grid * yz.val at sv
  obtain ⟨face, add_face, fv⟩ := spec_imp_exists
    (Usize.add_spec (x := offset) (y := stride) (by rw [ov, sv, yv, pv, rows_val]; omega))
  refine ⟨face, ?_, ?_, ?_, ?_⟩
  · simp only [ChannelLayout3.face_index, called, bind_tc_ok, UScalar.ofNatCore_val_eq,
      read_component c 0#usize (by simp), read_component c 1#usize (by simp),
      read_component c 2#usize (by simp), added_next,
      read_component grid.shape 1#usize (by simp), different, ↓reduceIte,
      added_offset, read_component grid.shape 0#usize (by simp), sub_rows,
      mul_rows, add_y, mul_x, add_face]
  · simp only [fv, ov, sv, yv, pv, rows_val]
    rw [cx, cy, cz]
  · omega
  · simpa only [fv, ov, sv, yv, pv, rows_val] using total_bound

/-- All tail/axis calls are total and every returned word is in the compact vector. -/
theorem face_index_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (axis : Axis3) :
    ∃ result : Option Usize, ChannelLayout3.face_index grid tail axis = ok result ∧
      ∀ face, result = some face → face.val < grid.faces.val := by
  by_cases inside : tail.val < grid.cells.val
  · cases axis with
    | X => exact ⟨some tail, face_index_x grid admitted tail inside, by
        intro face same; cases Option.some.inj same
        have := admitted.faces_exact; omega⟩
    | Z =>
      obtain ⟨face, call, _, bound⟩ := face_index_z grid admitted tail inside
      exact ⟨some face, call, by intro other same; cases Option.some.inj same; exact bound⟩
    | Y =>
      have bound : tail.val / nx grid % ny grid < ny grid :=
        Nat.mod_lt _ (by have := admitted.ny_min; omega)
      by_cases upper : tail.val / nx grid % ny grid + 1 = ny grid
      · exact ⟨none, face_index_y_upper grid admitted tail inside upper, by simp⟩
      · obtain ⟨face, call, _, _, bounded⟩ := face_index_y_interior grid admitted tail inside (by omega)
        exact ⟨some face, call, by
          intro other same; cases Option.some.inj same
          have := admitted.faces_exact; omega⟩
  · exact ⟨none, face_index_out_of_range grid tail (by omega) axis, by simp⟩

/-- Total source encoding, including ordinary rejection of arbitrary triples. -/
theorem cell_index_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (coordinates : Triple) :
    ∃ result : Option Usize, ChannelLayout3.cell_index grid coordinates = ok result ∧
      ∀ tail, result = some tail → tail.val < grid.cells.val := by
  by_cases inside : CoordinatesInRange grid coordinates
  · obtain ⟨tail, call, _, bound⟩ := cell_index_spec grid admitted coordinates inside
    exact ⟨some tail, call, by intro other same; cases Option.some.inj same; exact bound⟩
  · exact ⟨none, cell_index_out_of_range grid coordinates inside, by simp⟩

end Navier.Channel3
