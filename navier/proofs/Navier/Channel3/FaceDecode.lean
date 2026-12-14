import Navier.Channel3.FaceIndex

/-! The actual compact face decoder succeeds on every stored slot. Its
normal branch is proved nonempty before dividing by ny-1. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

abbrev triple (x y z : Usize) : Triple := Std.Array.make 3#usize [x, y, z]

@[simp] theorem component_triple_x (x y z : Usize) : component (triple x y z) 0 = x := rfl
@[simp] theorem component_triple_y (x y z : Usize) : component (triple x y z) 1 = y := rfl
@[simp] theorem component_triple_z (x y z : Usize) : component (triple x y z) 2 = z := rfl

/-- The periodic successor is computed by the same checked increment as Rust. -/
theorem wrapped_successor (word bound : Usize) (inside : word.val < bound.val) :
    ∃ inc next : Usize, word + 1#usize = ok inc ∧
      (if inc = bound then ok 0#usize else ok inc) = ok next ∧
      next.val = (if word.val + 1 = bound.val then 0 else word.val + 1) ∧
      next.val < bound.val := by
  obtain ⟨inc, called, iv⟩ := successor_spec word bound inside
  by_cases equal : inc = bound
  · have same : word.val + 1 = bound.val := by
      have := congrArg UScalar.val equal; omega
    exact ⟨inc, 0#usize, called, by simp [equal], by simp [same], by scalar_tac⟩
  · have different : word.val + 1 ≠ bound.val := by
      intro same
      exact equal (UScalar.eq_of_val_eq (by omega))
    exact ⟨inc, inc, called, by simp [equal], by simp [different, iv], by omega⟩

/-- The endpoint and component-row properties used by incidence and walls. -/
structure FaceBounds (grid : ChannelLayout3) (face : ChannelFace3) : Prop where
  tail_bound : face.tail.val < grid.cells.val
  head_bound : face.head.val < grid.cells.val
  normal_row : face.axis = .Y → face.tail.val / nx grid % ny grid < ny grid - 1

/-- Positive X endpoints include the actual source periodic seam. -/
theorem face_x_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (inside : face.val < grid.cells.val) :
    ∃ decoded : ChannelFace3, ChannelLayout3.face grid face = ok (some decoded) ∧
      decoded.axis = .X ∧ decoded.tail = face ∧
      decoded.head.val / nx grid % ny grid = decoded.tail.val / nx grid % ny grid ∧
      decoded.head.val = (if face.val % nx grid + 1 = nx grid then 0 else face.val % nx grid + 1) +
        nx grid * (face.val / nx grid % ny grid + ny grid * (face.val / nx grid / ny grid)) ∧ FaceBounds grid decoded := by
  have faces_inside : face.val < grid.faces.val := by have := admitted.faces_exact; omega
  obtain ⟨c, called, cx, cy, cz, range⟩ := coordinates_spec grid admitted face inside
  obtain ⟨inc, next, inc_call, step, next_value, next_bound⟩ := wrapped_successor
    (component c 0) (component grid.shape 0) range.1
  have next_range : CoordinatesInRange grid (triple next (component c 1) (component c 2)) :=
    ⟨next_bound, range.2⟩
  obtain ⟨head, head_call, head_value, head_bound⟩ := cell_index_spec grid admitted _ next_range
  have head_row : head.val / nx grid % ny grid = face.val / nx grid % ny grid := by
    have digits := encode_decode (nx grid) (ny grid) next.val (component c 1).val (component c 2).val
      (by have := admitted.nx_min; omega) (by have := admitted.ny_min; omega) next_range.1 range.2.1
    simpa only [head_value, encode, component_triple_x, component_triple_y, component_triple_z,
      digits.2.1] using cy
  have head_nat : head.val = (if face.val % nx grid + 1 = nx grid then 0 else face.val % nx grid + 1) +
      nx grid * (face.val / nx grid % ny grid + ny grid * (face.val / nx grid / ny grid)) := by
    simpa only [head_value, encode, component_triple_x, component_triple_y, component_triple_z, nx, ny, cx, cy, cz]
      using congrArg (fun digit => digit + nx grid * ((component c 1).val + ny grid * (component c 2).val)) next_value
  refine ⟨⟨.X, face, head⟩, ?_, rfl, rfl, head_row, head_nat, ⟨inside, head_bound, by simp⟩⟩
  have outside : ¬face ≥ grid.faces := by simpa only [UScalar.le_equiv] using Nat.not_le.mpr faces_inside
  have first : face < grid.cells := (UScalar.lt_equiv _ _).mpr inside
  simp only [ChannelLayout3.face, outside, first, ↓reduceIte,
    read_component grid.shape 0#usize (by simp), read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp), bind_tc_ok, called,
    read_component c 0#usize (by simp), read_component c 1#usize (by simp),
    read_component c 2#usize (by simp), UScalar.ofNatCore_val_eq, inc_call, step, head_call]
/-- Positive Z endpoints include the actual source periodic seam. -/
theorem face_z_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (inside : face.val < grid.faces.val)
    (block : grid.cells.val + grid.normal_faces.val ≤ face.val) :
    ∃ decoded : ChannelFace3, ChannelLayout3.face grid face = ok (some decoded) ∧
      decoded.axis = .Z ∧ decoded.tail.val = face.val - grid.cells.val - grid.normal_faces.val ∧
      decoded.head.val / nx grid % ny grid = decoded.tail.val / nx grid % ny grid ∧
      decoded.head.val = decoded.tail.val % nx grid + nx grid *
        (decoded.tail.val / nx grid % ny grid + ny grid *
          (if decoded.tail.val / nx grid / ny grid + 1 = nz grid then 0 else decoded.tail.val / nx grid / ny grid + 1)) ∧ FaceBounds grid decoded := by
  have count_max : grid.faces.val ≤ Usize.max := by scalar_tac
  obtain ⟨offset, offset_call, ov⟩ := spec_imp_exists
    (Usize.add_spec (x := grid.cells) (y := grid.normal_faces) (by have := admitted.faces_exact; omega))
  obtain ⟨first, first_call, fv⟩ := spec_imp_exists
    (Usize.sub_spec (x := face) (y := grid.cells) (by scalar_tac))
  obtain ⟨tail, tail_call, tv⟩ := spec_imp_exists
    (Usize.sub_spec (x := first) (y := grid.normal_faces) (by have := fv.1; scalar_tac))
  have tail_value : tail.val = face.val - grid.cells.val - grid.normal_faces.val := by
    rw [tv.1, fv.1]
  have tail_bound : tail.val < grid.cells.val := by
    have := admitted.faces_exact; omega
  obtain ⟨c, called, cx, cy, cz, range⟩ := coordinates_spec grid admitted tail tail_bound
  obtain ⟨inc, next, inc_call, step, next_value, next_bound⟩ := wrapped_successor
    (component c 2) (component grid.shape 2) range.2.2
  have next_range : CoordinatesInRange grid (triple (component c 0) (component c 1) next) :=
    ⟨range.1, range.2.1, next_bound⟩
  obtain ⟨head, head_call, head_value, head_bound⟩ := cell_index_spec grid admitted _ next_range
  have head_row : head.val / nx grid % ny grid = tail.val / nx grid % ny grid := by
    have digits := encode_decode (nx grid) (ny grid) (component c 0).val (component c 1).val next.val
      (by have := admitted.nx_min; omega) (by have := admitted.ny_min; omega) range.1 range.2.1
    simpa only [head_value, encode, component_triple_x, component_triple_y, component_triple_z,
      digits.2.1] using cy
  have head_nat : head.val = tail.val % nx grid + nx grid *
      (tail.val / nx grid % ny grid + ny grid *
        (if tail.val / nx grid / ny grid + 1 = nz grid then 0 else tail.val / nx grid / ny grid + 1)) := by
    simpa only [head_value, encode, component_triple_x, component_triple_y, component_triple_z, nx, ny, nz, cx, cy, cz]
      using congrArg (fun digit => (component c 0).val + nx grid * ((component c 1).val + ny grid * digit)) next_value
  refine ⟨⟨.Z, tail, head⟩, ?_, rfl, tail_value, head_row, head_nat, ⟨tail_bound, head_bound, by simp⟩⟩
  have outside : ¬face ≥ grid.faces := by simpa only [UScalar.le_equiv] using Nat.not_le.mpr inside
  have not_x : ¬face < grid.cells := by simpa only [UScalar.lt_equiv] using Nat.not_lt.mpr (by omega : grid.cells.val ≤ face.val)
  have not_y : ¬face < offset := by simpa only [UScalar.lt_equiv, ov] using Nat.not_lt.mpr block
  simp only [ChannelLayout3.face, outside, not_x, not_y, ↓reduceIte,
    read_component grid.shape 0#usize (by simp), read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp), bind_tc_ok, offset_call, first_call,
    tail_call, called, read_component c 0#usize (by simp),
    read_component c 1#usize (by simp), read_component c 2#usize (by simp),
    UScalar.ofNatCore_val_eq, inc_call, step, head_call]

/-- The compact normal block is decoded only after its strictly positive row
count has been established from the actual stored index. -/
theorem face_y_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (lower : grid.cells.val ≤ face.val)
    (upper : face.val < grid.cells.val + grid.normal_faces.val) :
    ∃ decoded : ChannelFace3, ChannelLayout3.face grid face = ok (some decoded) ∧
      decoded.axis = .Y ∧ decoded.head.val = decoded.tail.val + nx grid ∧
      decoded.tail.val = (face.val - grid.cells.val) % nx grid + nx grid *
        ((face.val - grid.cells.val) / nx grid % (ny grid - 1) + ny grid *
          ((face.val - grid.cells.val) / nx grid / (ny grid - 1))) ∧ FaceBounds grid decoded := by
  have faces_inside : face.val < grid.faces.val := by have := admitted.faces_exact; omega
  have rows_positive : 0 < ny grid - 1 := by
    by_contra no
    have zero : ny grid - 1 = 0 := by omega
    have := admitted.normal_exact
    simp only [zero, Nat.mul_zero, Nat.zero_mul] at this
    omega
  have nx_positive : 0 < nx grid := by have := admitted.nx_min; omega
  have counts_max : grid.faces.val ≤ Usize.max := by scalar_tac
  obtain ⟨offset, offset_call, ov⟩ := spec_imp_exists
    (Usize.add_spec (x := grid.cells) (y := grid.normal_faces) (by have := admitted.faces_exact; omega))
  obtain ⟨localWord, local_call, lv⟩ := spec_imp_exists
    (Usize.sub_spec (x := face) (y := grid.cells) (by scalar_tac))
  have local_bound : localWord.val < grid.normal_faces.val := by have := lv.1; omega
  obtain ⟨yz, div_x, yzv⟩ := spec_imp_exists
    (Usize.div_spec (x := localWord) (y := component grid.shape 0) (by change nx grid ≠ 0; omega))
  obtain ⟨x, rem_x, xv⟩ := spec_imp_exists
    (Usize.rem_spec (x := localWord) (y := component grid.shape 0) (by change nx grid ≠ 0; omega))
  obtain ⟨rows, sub_rows, rv⟩ := spec_imp_exists
    (Usize.sub_spec (x := component grid.shape 1) (y := 1#usize)
      (by change (1 : Nat) ≤ ny grid; exact admitted.ny_min))
  have rows_value : rows.val = ny grid - 1 := by simpa only [UScalar.ofNatCore_val_eq, ny] using rv.1
  obtain ⟨y, rem_y, yv⟩ := spec_imp_exists
    (Usize.rem_spec (x := yz) (y := rows) (by omega))
  obtain ⟨z, div_y, zv⟩ := spec_imp_exists
    (Usize.div_spec (x := yz) (y := rows) (by omega))
  have xbound : x.val < nx grid := by change x.val = localWord.val % nx grid at xv; rw [xv]; exact Nat.mod_lt _ nx_positive
  have ybound : y.val < ny grid - 1 := by rw [yv, rows_value]; exact Nat.mod_lt _ rows_positive
  have yz_bound : yz.val < (ny grid - 1) * nz grid := by
    change yz.val = localWord.val / nx grid at yzv
    rw [yzv]
    apply (Nat.div_lt_iff_lt_mul nx_positive).mpr
    simpa only [admitted.normal_exact, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using local_bound
  have zbound : z.val < nz grid := by
    rw [zv, rows_value]
    exact (Nat.div_lt_iff_lt_mul rows_positive).mpr (by simpa [Nat.mul_comm] using yz_bound)
  have range : CoordinatesInRange grid (triple x y z) := ⟨xbound, by change y.val < ny grid; omega, zbound⟩
  obtain ⟨tail, tail_call, tail_value, tail_bound⟩ := cell_index_spec grid admitted _ range
  have head_bound : tail.val + nx grid < grid.cells.val := by
    have bounded := (nested_bound (nx grid) (ny grid) (nz grid) x.val (y.val + 1) z.val xbound (by omega) zbound).2
    rw [admitted.cells_exact, Nat.mul_assoc]
    rw [tail_value, encode, component_triple_x, component_triple_y, component_triple_z]
    convert bounded using 1; ring
  obtain ⟨head, head_call, hv⟩ := spec_imp_exists
    (Usize.add_spec (x := tail) (y := component grid.shape 0) (by
        change tail.val + nx grid ≤ Usize.max
        have cell_max : grid.cells.val ≤ Usize.max := by scalar_tac
        omega))
  change head.val = tail.val + nx grid at hv
  have normal_row : tail.val / nx grid % ny grid < ny grid - 1 := by
    have digits := encode_decode (nx grid) (ny grid) x.val y.val z.val nx_positive
      (by have := admitted.ny_min; omega) xbound (by omega)
    rw [tail_value, encode, component_triple_x, component_triple_y, component_triple_z, digits.2.1]
    exact ybound
  have tail_formula : tail.val = (face.val - grid.cells.val) % nx grid + nx grid *
      ((face.val - grid.cells.val) / nx grid % (ny grid - 1) + ny grid *
        ((face.val - grid.cells.val) / nx grid / (ny grid - 1))) := by
    rw [tail_value, encode, component_triple_x, component_triple_y, component_triple_z,
      xv, yv, zv, yzv, rows_value, lv.1]
    rfl
  refine ⟨⟨.Y, tail, head⟩, ?_, rfl, hv, tail_formula, ⟨tail_bound, by change head.val < grid.cells.val; omega, by intro _; exact normal_row⟩⟩
  have outside : ¬face ≥ grid.faces := by simpa only [UScalar.le_equiv] using Nat.not_le.mpr faces_inside
  have not_x : ¬face < grid.cells := by simpa only [UScalar.lt_equiv] using Nat.not_lt.mpr lower
  have is_y : face < offset := by simpa only [UScalar.lt_equiv, ov] using upper
  simp only [ChannelLayout3.face, outside, not_x, is_y, ↓reduceIte,
    read_component grid.shape 0#usize (by simp), read_component grid.shape 1#usize (by simp),
    read_component grid.shape 2#usize (by simp), bind_tc_ok, offset_call, local_call,
    UScalar.ofNatCore_val_eq, div_x, rem_x, sub_rows, rem_y, div_y, tail_call, head_call]

/-- Totality and endpoint safety for every actual stored face. -/
theorem face_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (inside : face.val < grid.faces.val) :
    ∃ decoded : ChannelFace3, ChannelLayout3.face grid face = ok (some decoded) ∧
      FaceBounds grid decoded := by
  by_cases x : face.val < grid.cells.val
  · obtain ⟨decoded, call, _, _, _, _, bounded⟩ := face_x_spec grid admitted face x
    exact ⟨decoded, call, bounded⟩
  · by_cases y : face.val < grid.cells.val + grid.normal_faces.val
    · obtain ⟨decoded, call, _, _, _, bounded⟩ := face_y_spec grid admitted face (by omega) y
      exact ⟨decoded, call, bounded⟩
    · obtain ⟨decoded, call, _, _, _, _, bounded⟩ := face_z_spec grid admitted face inside (by omega)
      exact ⟨decoded, call, bounded⟩

theorem face_out_of_range (grid : ChannelLayout3) (face : Usize)
    (outside : grid.faces.val ≤ face.val) : ChannelLayout3.face grid face = ok none := by
  have ge : face ≥ grid.faces := (UScalar.le_equiv _ _).mpr outside
  simp only [ChannelLayout3.face, ge, ↓reduceIte]

/-- A returned component index decodes with that same actual source axis. -/
theorem face_index_axis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail face : Usize) (axis : Axis3)
    (call : ChannelLayout3.face_index grid tail axis = ok (some face)) :
    ∃ record : ChannelFace3, ChannelLayout3.face grid face = ok (some record) ∧ record.axis = axis := by
  have inside : tail.val < grid.cells.val := by
    by_contra no
    rw [face_index_out_of_range grid tail (by omega) axis] at call
    cases call
  cases axis with
  | X =>
    have same : face = tail := Option.some.inj (Result.ok.inj (call.symm.trans (face_index_x grid admitted tail inside)))
    subst face
    obtain ⟨record, source, component, _, _, _, _⟩ := face_x_spec grid admitted tail inside
    exact ⟨record, source, component⟩
  | Y =>
    have row_bound : tail.val / nx grid % ny grid < ny grid :=
      Nat.mod_lt _ (by have := admitted.ny_min; omega)
    by_cases upper : tail.val / nx grid % ny grid + 1 = ny grid
    · rw [face_index_y_upper grid admitted tail inside upper] at call
      cases call
    · obtain ⟨word, indexed, _, low, high⟩ := face_index_y_interior grid admitted tail inside (by omega)
      have same : face = word := Option.some.inj (Result.ok.inj (call.symm.trans indexed))
      subst face
      obtain ⟨record, source, component, _, _⟩ := face_y_spec grid admitted word low high
      exact ⟨record, source, component⟩
  | Z =>
    obtain ⟨word, indexed, value, high⟩ := face_index_z grid admitted tail inside
    have same : face = word := Option.some.inj (Result.ok.inj (call.symm.trans indexed))
    subst face
    obtain ⟨record, source, component, _, _⟩ := face_z_spec grid admitted word high (by omega)
    exact ⟨record, source, component⟩

end Navier.Channel3
