import Navier.Channel3.Neighbors

/-! Source cell/face codec inverses and partial neighbor geometry. Y is an open
row chain; X/Z digits are periodic. No periodic Layout3 is fabricated. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.NeighborGeometry

/-- The actual component has ny rows tangentially and ny-1 normal rows. -/
def ComponentRange (grid : ChannelLayout3) (axis : Axis3) (coordinates : Triple) : Prop :=
  (component coordinates 0).val < nx grid ∧
  (component coordinates 1).val < rowCount grid axis ∧
  (component coordinates 2).val < nz grid

theorem rowCount_le (grid : ChannelLayout3) (axis : Axis3) : rowCount grid axis ≤ ny grid := by
  cases axis <;> simp only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem coordinates_range (grid : ChannelLayout3) (axis : Axis3) (coordinates : Triple)
    (range : ComponentRange grid axis coordinates) : CoordinatesInRange grid coordinates :=
  ⟨range.1, lt_of_lt_of_le range.2.1 (rowCount_le grid axis), range.2.2⟩

theorem coordinates_digits (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val) (c : Triple)
    (source : ChannelLayout3.coordinates grid tail = ok (some c)) :
    (component c 0).val = tail.val % nx grid ∧
      (component c 1).val = tail.val / nx grid % ny grid ∧
      (component c 2).val = tail.val / nx grid / ny grid := by
  obtain ⟨other, call, x, y, z, _⟩ := coordinates_spec grid admitted tail inside
  have same : other = c := Option.some.inj (Result.ok.inj (call.symm.trans source))
  simpa only [same] using And.intro x (And.intro y z)

theorem encode_of_coordinates (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (tail : Usize) (inside : tail.val < grid.cells.val) (c : Triple)
    (source : ChannelLayout3.coordinates grid tail = ok (some c)) : encode grid c = tail.val := by
  obtain ⟨x, y, z⟩ := coordinates_digits grid admitted tail inside c source
  rw [encode, x, y, z, Nat.mod_add_div, Nat.mod_add_div]

theorem decoded_range (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (record : ChannelFace3) (before : Triple)
    (bounds : FaceBounds grid record)
    (source : ChannelLayout3.coordinates grid record.tail = ok (some before)) :
    ComponentRange grid record.axis before := by
  obtain ⟨c, call, _, cy, _, range⟩ := coordinates_spec grid admitted record.tail bounds.tail_bound
  have same : c = before := Option.some.inj (Result.ok.inj (call.symm.trans source))
  subst c
  refine ⟨range.1, ?_, range.2.2⟩
  cases axis_eq : record.axis with
  | X => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using range.2.1
  | Y =>
    have normal := bounds.normal_row axis_eq
    simpa only [rowCount, isNormal, ↓reduceIte, cy] using normal
  | Z => simpa only [rowCount, isNormal, Bool.false_eq_true, ↓reduceIte] using range.2.1

/-- Indexing a component-range cell succeeds and decoding that face returns
that identical cell word and component. -/
theorem face_index_tail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (tail : Usize) (inside : tail.val < grid.cells.val)
    (c : Triple) (source : ChannelLayout3.coordinates grid tail = ok (some c))
    (range : ComponentRange grid axis c) :
    ∃ face : Usize, ∃ record : ChannelFace3,
      ChannelLayout3.face_index grid tail axis = ok (some face) ∧
      ChannelLayout3.face grid face = ok (some record) ∧
      face.val < grid.faces.val ∧ record.axis = axis ∧ record.tail = tail := by
  obtain ⟨cx, cy, cz⟩ := coordinates_digits grid admitted tail inside c source
  have encoded := encode_of_coordinates grid admitted tail inside c source
  have coords_range := coordinates_range grid axis c range
  cases axis with
  | X =>
    obtain ⟨record, decoded, axis_value, tail_value, _, _, _⟩ := face_x_spec grid admitted tail inside
    exact ⟨tail, record, face_index_x grid admitted tail inside, decoded,
      by have := admitted.faces_exact; omega, axis_value, tail_value⟩
  | Z =>
    obtain ⟨face, indexed, fv, face_bound⟩ := face_index_z grid admitted tail inside
    obtain ⟨record, decoded, axis_value, tv, _, _, _⟩ := face_z_spec grid admitted face face_bound (by omega)
    have same_tail : record.tail = tail := UScalar.eq_of_val_eq (by omega)
    exact ⟨face, record, indexed, decoded, face_bound, axis_value, same_tail⟩
  | Y =>
    have row_bound : (component c 1).val < ny grid - 1 := by
      simpa only [ComponentRange, rowCount, isNormal, ↓reduceIte] using range.2.1
    have interior : tail.val / nx grid % ny grid + 1 < ny grid := by omega
    obtain ⟨face, indexed, fv, lower, upper⟩ := face_index_y_interior grid admitted tail inside interior
    obtain ⟨record, decoded, axis_value, _, tv, _⟩ := face_y_spec grid admitted face lower upper
    have local_value : face.val - grid.cells.val = (component c 0).val + nx grid *
        ((component c 1).val + (ny grid - 1) * (component c 2).val) := by
      rw [← cx, ← cy, ← cz] at fv
      omega
    have digits := encode_decode (nx grid) (ny grid - 1)
      (component c 0).val (component c 1).val (component c 2).val
      (by have := admitted.nx_min; omega) (by omega) range.1 row_bound
    have same_tail : record.tail = tail := by
      apply UScalar.eq_of_val_eq
      rw [tv, local_value, digits.1, digits.2.1, digits.2.2]
      exact encoded
    exact ⟨face, record, indexed, decoded,
      by have := admitted.faces_exact; omega, axis_value, same_tail⟩

/-- Every stored source slot re-encodes from its actual decoded component/tail. -/
theorem face_index_of_face (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (inside : face.val < grid.faces.val) (record : ChannelFace3)
    (source : ChannelLayout3.face grid face = ok (some record)) :
    ChannelLayout3.face_index grid record.tail record.axis = ok (some face) := by
  by_cases x : face.val < grid.cells.val
  · obtain ⟨other, call, axis, tail, _, _, _⟩ := face_x_spec grid admitted face x
    have same : other = record := Option.some.inj (Result.ok.inj (call.symm.trans source))
    subst other
    rw [axis, tail]
    exact face_index_x grid admitted face x
  · by_cases y : face.val < grid.cells.val + grid.normal_faces.val
    · obtain ⟨other, call, axis, _, tv, bounds⟩ := face_y_spec grid admitted face (by omega) y
      have same : other = record := Option.some.inj (Result.ok.inj (call.symm.trans source))
      subst other
      have rows_positive : 0 < ny grid - 1 := by
        by_contra no
        have zero : ny grid - 1 = 0 := by omega
        have := admitted.normal_exact
        simp only [zero, Nat.mul_zero, Nat.zero_mul] at this
        omega
      have px : 0 < nx grid := by have := admitted.nx_min; omega
      let localIndex := face.val - grid.cells.val
      have xb : localIndex % nx grid < nx grid := Nat.mod_lt _ px
      have yb : localIndex / nx grid % (ny grid - 1) < ny grid :=
        lt_of_lt_of_le (Nat.mod_lt _ rows_positive) (Nat.sub_le _ _)
      have digits := encode_decode (nx grid) (ny grid)
        (localIndex % nx grid) (localIndex / nx grid % (ny grid - 1))
        (localIndex / nx grid / (ny grid - 1)) px (by have := admitted.ny_min; omega) xb yb
      have cx : record.tail.val % nx grid = localIndex % nx grid := by rw [tv]; exact digits.1
      have cy : record.tail.val / nx grid % ny grid = localIndex / nx grid % (ny grid - 1) := by rw [tv]; exact digits.2.1
      have cz : record.tail.val / nx grid / ny grid = localIndex / nx grid / (ny grid - 1) := by rw [tv]; exact digits.2.2
      obtain ⟨returned, indexed, fv, _, _⟩ := face_index_y_interior grid admitted record.tail bounds.tail_bound
        (by have row := bounds.normal_row axis; omega)
      have returned_value : returned.val = face.val := by
        rw [fv, cx, cy, cz, Nat.mod_add_div, Nat.add_assoc, Nat.mod_add_div]
        dsimp only [localIndex]
        omega
      have same_word : returned = face := UScalar.eq_of_val_eq returned_value
      simpa only [axis, same_word] using indexed
    · obtain ⟨other, call, axis, tail, _, _, bounds⟩ := face_z_spec grid admitted face inside (by omega)
      have same : other = record := Option.some.inj (Result.ok.inj (call.symm.trans source))
      subst other
      obtain ⟨returned, indexed, fv, _⟩ := face_index_z grid admitted record.tail bounds.tail_bound
      have same_word : returned = face := UScalar.eq_of_val_eq (by omega)
      simpa only [axis, same_word] using indexed

end Navier.Channel3.NeighborGeometry
