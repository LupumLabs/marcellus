import Navier.Grid3.FaceTable

/-!
Source correspondence for the bounded integer momentum stencil. All semantic
indices use finite carriers; periodic neighbors are selected from proved source
calls without a fallback. No floating capture or numerical acceptance is proved
here.
-/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stencil

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumStencil

noncomputable section

open FaceTable

/-- The velocity component is retained across every spatial stencil direction. -/
def velocityFace (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) : Faces grid :=
  FaceTable.encode grid admitted
    ((FaceTable.decode grid admitted face).1,
      FaceTable.neighbor grid admitted (axisOf direction) forward
        (FaceTable.tail grid admitted face))

theorem velocityFace_decode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) :
    FaceTable.decode grid admitted (velocityFace grid admitted face direction forward) =
      ((FaceTable.decode grid admitted face).1,
        FaceTable.neighbor grid admitted (axisOf direction) forward
          (FaceTable.tail grid admitted face)) :=
  FaceTable.decode_encode grid admitted _

/-- Each spatial stencil neighbor is the actual production neighbor call. -/
theorem neighbor_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) :
    Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face))
      (axisOf direction) forward =
        ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted
          (axisOf direction) forward (FaceTable.tail grid admitted face)))) :=
  FaceTable.neighbor_source grid admitted (axisOf direction) forward _

/-- The same-component velocity index is returned by the actual face-index body. -/
theorem velocityFace_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) :
    Layout3.face_index grid
      (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf direction) forward
        (FaceTable.tail grid admitted face)))
      (FaceTable.axis grid admitted face) =
        ok (some (wordOfFin grid.faces (velocityFace grid admitted face direction forward))) := by
  simpa only [velocityFace, FaceTable.tail, FaceTable.axis, FaceTable.decode_encode]
    using FaceTable.face_index_source grid admitted
      (velocityFace grid admitted face direction forward)

/-- Every array read carries the proved three-element bound. -/
def tripleAt (values : Triple) (direction : Fin 3) : Std.Usize :=
  values.val[direction.val]'(by simp)

theorem triple_index_source (values : Triple) (direction : Fin 3) :
    Std.Array.index_usize values (wordOfFin 3#usize direction) =
      ok (tripleAt values direction) := by
  have within : (wordOfFin 3#usize direction).val < values.val.length := by
    rw [wordOfFin_val]
    have length : values.val.length = 3 := by simp
    rw [length]
    exact direction.isLt
  obtain ⟨word, called, value⟩ := spec_imp_exists
    (Std.Array.index_usize_spec values (wordOfFin 3#usize direction) within)
  have same : word = tripleAt values direction := by
    simpa only [tripleAt, wordOfFin_val] using value
  simpa only [same] using called

def shiftedWords (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (forward : Bool) : Triple :=
  Std.Array.make 3#usize
    [wordOfFin grid.faces (velocityFace grid admitted face 0 forward),
      wordOfFin grid.faces (velocityFace grid admitted face 1 forward),
      wordOfFin grid.faces (velocityFace grid admitted face 2 forward)]

theorem shiftedWords_at (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) :
    tripleAt (shiftedWords grid admitted face forward) direction =
      wordOfFin grid.faces (velocityFace grid admitted face direction forward) := by
  fin_cases direction <;> rfl

/-- The exact source object described entirely by proved finite indices. -/
def expected (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : MomentumStencil3 where
  face := wordOfFin grid.faces face
  component := wordOfFin 3#usize (FaceTable.decode grid admitted face).1
  tail := wordOfFin grid.cells (FaceTable.tail grid admitted face)
  head := wordOfFin grid.cells (FaceTable.head grid admitted face)
  ahead := shiftedWords grid admitted face true
  back := shiftedWords grid admitted face false

structure IndexCorrespondence (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3) : Prop where
  face_word : stencil.face = wordOfFin grid.faces face
  component : stencil.component = wordOfFin 3#usize (FaceTable.decode grid admitted face).1
  tail : stencil.tail = wordOfFin grid.cells (FaceTable.tail grid admitted face)
  head : stencil.head = wordOfFin grid.cells (FaceTable.head grid admitted face)
  ahead : ∀ direction : Fin 3, tripleAt stencil.ahead direction =
    wordOfFin grid.faces (velocityFace grid admitted face direction true)
  back : ∀ direction : Fin 3, tripleAt stencil.back direction =
    wordOfFin grid.faces (velocityFace grid admitted face direction false)

theorem expected_correspondence (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : IndexCorrespondence grid admitted face (expected grid admitted face) :=
  ⟨rfl, rfl, rfl, rfl, (fun direction => shiftedWords_at grid admitted face direction true),
    (fun direction => shiftedWords_at grid admitted face direction false)⟩

private theorem selected_axis (position : Fin 3) :
    (if wordOfFin 3#usize position = 0#usize then ok Axis3.X
      else if wordOfFin 3#usize position = 1#usize then ok Axis3.Y else ok Axis3.Z) =
      ok (axisOf position) := by
  fin_cases position
  · change (if 0#usize = 0#usize then ok Axis3.X
      else if 0#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.X
    simp only [ite_true]
  · change (if 1#usize = 0#usize then ok Axis3.X
      else if 1#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.Y
    have different : (1#usize : Std.Usize) ≠ 0#usize := by scalar_tac
    simp only [different, ↓reduceIte]
  · change (if 2#usize = 0#usize then ok Axis3.X
      else if 2#usize = 1#usize then ok Axis3.Y else ok Axis3.Z) = ok Axis3.Z
    have different_zero : (2#usize : Std.Usize) ≠ 0#usize := by scalar_tac
    have different_one : (2#usize : Std.Usize) ≠ 1#usize := by scalar_tac
    simp only [different_zero, different_one, ↓reduceIte]

private theorem shifted_add (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Fin 3) (forward : Bool) (offset : Std.Usize)
    (offset_value : offset.val = (FaceTable.decode grid admitted face).1.val * grid.cells.val) :
    offset + wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf direction) forward
        (FaceTable.tail grid admitted face)) =
      ok (wordOfFin grid.faces (velocityFace grid admitted face direction forward)) := by
  have target_value : (wordOfFin grid.faces
      (velocityFace grid admitted face direction forward)).val =
      offset.val + (wordOfFin grid.cells (FaceTable.neighbor grid admitted
        (axisOf direction) forward (FaceTable.tail grid admitted face))).val := by
    simp only [wordOfFin_val, velocityFace, FaceTable.encode_val, offset_value]
  have target_bound : (wordOfFin grid.faces
      (velocityFace grid admitted face direction forward)).val ≤ Usize.max := by scalar_tac
  obtain ⟨word, called, value⟩ := spec_imp_exists
    (Usize.add_spec (x := offset) (y := wordOfFin grid.cells
      (FaceTable.neighbor grid admitted (axisOf direction) forward
        (FaceTable.tail grid admitted face))) (by omega))
  have same : word = wordOfFin grid.faces (velocityFace grid admitted face direction forward) :=
    UScalar.eq_of_val_eq (value.trans target_value.symm)
  simpa only [same] using called

/-- Refusal is before division and does not require constructor admission. -/
theorem new_out_of_range (grid : Layout3) (face : Std.Usize)
    (outside : grid.faces.val ≤ face.val) : MomentumStencil3.new grid face = ok none := by
  have ge : face ≥ grid.faces := (UScalar.le_equiv _ _).mpr outside
  simp only [MomentumStencil3.new, Layout3.face_count, bind_tc_ok, ge, ↓reduceIte]

/-- The actual checked source constructor returns every typed stencil exactly. -/
theorem new_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    MomentumStencil3.new grid (wordOfFin grid.faces face) =
      ok (some (expected grid admitted face)) := by
  have positive := cells_positive grid admitted
  have nonzero : grid.cells.val ≠ 0 := by omega
  obtain ⟨position, divided, position_value⟩ := spec_imp_exists
    (Usize.div_spec (x := wordOfFin grid.faces face) (y := grid.cells) nonzero)
  obtain ⟨cell, remainder, cell_value⟩ := spec_imp_exists
    (Usize.rem_spec (x := wordOfFin grid.faces face) (y := grid.cells) nonzero)
  have position_same : position = wordOfFin 3#usize (FaceTable.decode grid admitted face).1 := by
    apply UScalar.eq_of_val_eq
    simpa only [wordOfFin_val, FaceTable.decode] using position_value
  have cell_same : cell = wordOfFin grid.cells (FaceTable.tail grid admitted face) := by
    apply UScalar.eq_of_val_eq
    simpa only [wordOfFin_val, FaceTable.tail, FaceTable.decode] using cell_value
  rw [position_same] at divided
  rw [cell_same] at remainder
  have position_bound : (wordOfFin 3#usize (FaceTable.decode grid admitted face).1).val < 3 := by
    simpa only [wordOfFin_val] using (FaceTable.decode grid admitted face).1.isLt
  have face_max : grid.faces.val ≤ Usize.max := by scalar_tac
  have offset_bound : (wordOfFin 3#usize (FaceTable.decode grid admitted face).1).val *
      grid.cells.val ≤ Usize.max := by
    have product := Nat.mul_le_mul_right grid.cells.val (show
      (wordOfFin 3#usize (FaceTable.decode grid admitted face).1).val ≤ 3 by omega)
    rw [← admitted.faces_exact] at product
    omega
  obtain ⟨offset, multiplied, offset_value⟩ := spec_imp_exists
    (Usize.mul_spec (x := wordOfFin 3#usize (FaceTable.decode grid admitted face).1)
      (y := grid.cells) offset_bound)
  rw [wordOfFin_val] at offset_value
  have x_ahead := neighbor_source grid admitted face 0 true
  have y_ahead := neighbor_source grid admitted face 1 true
  have z_ahead := neighbor_source grid admitted face 2 true
  have x_back := neighbor_source grid admitted face 0 false
  have y_back := neighbor_source grid admitted face 1 false
  have z_back := neighbor_source grid admitted face 2 false
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.X true =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 0) true
      (FaceTable.tail grid admitted face)))) at x_ahead
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Y true =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 1) true
      (FaceTable.tail grid admitted face)))) at y_ahead
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Z true =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 2) true
      (FaceTable.tail grid admitted face)))) at z_ahead
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.X false =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 0) false
      (FaceTable.tail grid admitted face)))) at x_back
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Y false =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 1) false
      (FaceTable.tail grid admitted face)))) at y_back
  change Layout3.neighbor grid (wordOfFin grid.cells (FaceTable.tail grid admitted face)) Axis3.Z false =
    ok (some (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf 2) false
      (FaceTable.tail grid admitted face)))) at z_back
  have pressure_head : Layout3.neighbor grid
      (wordOfFin grid.cells (FaceTable.tail grid admitted face))
      (axisOf (FaceTable.decode grid admitted face).1) true =
        ok (some (wordOfFin grid.cells (FaceTable.head grid admitted face))) := by
    simpa only [FaceTable.axis] using FaceTable.head_source grid admitted face
  have lt : ¬wordOfFin grid.faces face ≥ grid.faces := by
    simpa only [UScalar.le_equiv, wordOfFin_val] using Nat.not_le.mpr face.isLt
  simp only [MomentumStencil3.new, Layout3.face_count, Layout3.impl.cells,
    bind_tc_ok, lt, ↓reduceIte, divided, remainder,
    selected_axis, pressure_head,
    x_ahead, y_ahead, z_ahead, x_back, y_back, z_back, multiplied,
    shifted_add grid admitted face 0 true offset offset_value,
    shifted_add grid admitted face 1 true offset offset_value,
    shifted_add grid admitted face 2 true offset offset_value,
    shifted_add grid admitted face 0 false offset offset_value,
    shifted_add grid admitted face 1 false offset offset_value,
    shifted_add grid admitted face 2 false offset offset_value,
    expected, shiftedWords]

theorem new_correspondence (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3)
    (actual : MomentumStencil3.new grid (wordOfFin grid.faces face) = ok (some stencil)) :
    IndexCorrespondence grid admitted face stencil := by
  have same : stencil = expected grid admitted face :=
    Option.some.inj (Result.ok.inj (actual.symm.trans (new_spec grid admitted face)))
  exact same ▸ expected_correspondence grid admitted face

/-- A successful actual call has an in-range source face and the unique exact object. -/
theorem successful_exact (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Std.Usize) (stencil : MomentumStencil3)
    (actual : MomentumStencil3.new grid face = ok (some stencil)) :
    ∃ typed : Faces grid, face = wordOfFin grid.faces typed ∧
      stencil = expected grid admitted typed ∧ IndexCorrespondence grid admitted typed stencil := by
  have inside : face.val < grid.faces.val := by
    by_contra outside
    rw [new_out_of_range grid face (by omega)] at actual
    cases actual
  let typed : Faces grid := ⟨face.val, inside⟩
  have same : face = wordOfFin grid.faces typed := by
    apply UScalar.eq_of_val_eq
    simp only [wordOfFin_val]
    rfl
  have computed := new_spec grid admitted typed
  rw [← same, actual] at computed
  have stencil_same : stencil = expected grid admitted typed :=
    Option.some.inj (Result.ok.inj computed)
  exact ⟨typed, same, stencil_same, stencil_same ▸ expected_correspondence grid admitted typed⟩

theorem new_refusal_iff (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Std.Usize) : MomentumStencil3.new grid face = ok none ↔ grid.faces.val ≤ face.val := by
  constructor
  · intro refused
    by_contra inside
    let typed : Faces grid := ⟨face.val, by omega⟩
    have same : wordOfFin grid.faces typed = face := by
      apply UScalar.eq_of_val_eq
      simp only [wordOfFin_val]
      rfl
    have computed := new_spec grid admitted typed
    rw [same, refused] at computed
    cases computed
  · exact new_out_of_range grid face

/-- The six immutable methods return precisely the source object's stored fields. -/
theorem getters_retain (stencil : MomentumStencil3) :
    MomentumStencil3.impl.face stencil = ok stencil.face ∧
    MomentumStencil3.impl.component stencil = ok stencil.component ∧
    MomentumStencil3.impl.tail stencil = ok stencil.tail ∧
    MomentumStencil3.impl.head stencil = ok stencil.head ∧
    MomentumStencil3.impl.ahead stencil = ok stencil.ahead ∧
    MomentumStencil3.impl.back stencil = ok stencil.back :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem correspondence_bounds (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3)
    (correspondence : IndexCorrespondence grid admitted face stencil) :
    stencil.face.val < grid.faces.val ∧ stencil.component.val < 3 ∧
      stencil.tail.val < grid.cells.val ∧ stencil.head.val < grid.cells.val ∧
      ∀ direction : Fin 3, (tripleAt stencil.ahead direction).val < grid.faces.val ∧
        (tripleAt stencil.back direction).val < grid.faces.val := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [correspondence.face_word, wordOfFin_val] using face.isLt
  · simpa only [correspondence.component, wordOfFin_val] using (FaceTable.decode grid admitted face).1.isLt
  · simpa only [correspondence.tail, wordOfFin_val] using (FaceTable.tail grid admitted face).isLt
  · simpa only [correspondence.head, wordOfFin_val] using (FaceTable.head grid admitted face).isLt
  · intro direction
    exact ⟨by simpa only [correspondence.ahead, wordOfFin_val] using
      (velocityFace grid admitted face direction true).isLt,
      by simpa only [correspondence.back, wordOfFin_val] using
      (velocityFace grid admitted face direction false).isLt⟩

/-- Re-indexing the retained component and tail returns the retained source face. -/
theorem correspondence_roundtrip (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3)
    (correspondence : IndexCorrespondence grid admitted face stencil) :
    Layout3.face_index grid stencil.tail (FaceTable.axis grid admitted face) = ok (some stencil.face) := by
  simpa only [correspondence.tail, correspondence.face_word] using FaceTable.face_index_source grid admitted face

/-- Pressure head and all six same-component velocity faces execute at the proved indices. -/
theorem correspondence_neighbors (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (stencil : MomentumStencil3)
    (correspondence : IndexCorrespondence grid admitted face stencil) :
    Layout3.neighbor grid stencil.tail (FaceTable.axis grid admitted face) true =
      ok (some stencil.head) ∧
    ∀ direction : Fin 3,
      Layout3.face_index grid
        (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf direction) true
          (FaceTable.tail grid admitted face))) (FaceTable.axis grid admitted face) =
            ok (some (tripleAt stencil.ahead direction)) ∧
      Layout3.face_index grid
        (wordOfFin grid.cells (FaceTable.neighbor grid admitted (axisOf direction) false
          (FaceTable.tail grid admitted face))) (FaceTable.axis grid admitted face) =
            ok (some (tripleAt stencil.back direction)) := by
  refine ⟨?_, ?_⟩
  · simpa only [correspondence.tail, correspondence.head] using FaceTable.head_source grid admitted face
  · intro direction
    exact ⟨by simpa only [correspondence.ahead] using velocityFace_source grid admitted face direction true,
      by simpa only [correspondence.back] using velocityFace_source grid admitted face direction false⟩

end
end Navier.Grid3.MomentumStencil

/-- info: 'Navier.Grid3.MomentumStencil.velocityFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.velocityFace

/-- info: 'Navier.Grid3.MomentumStencil.velocityFace_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.velocityFace_decode

/-- info: 'Navier.Grid3.MomentumStencil.neighbor_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.neighbor_source

/-- info: 'Navier.Grid3.MomentumStencil.velocityFace_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.velocityFace_source

/-- info: 'Navier.Grid3.MomentumStencil.tripleAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.tripleAt

/-- info: 'Navier.Grid3.MomentumStencil.triple_index_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.triple_index_source

/-- info: 'Navier.Grid3.MomentumStencil.shiftedWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.shiftedWords

/-- info: 'Navier.Grid3.MomentumStencil.shiftedWords_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.shiftedWords_at

/-- info: 'Navier.Grid3.MomentumStencil.expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.expected

/-- info: 'Navier.Grid3.MomentumStencil.IndexCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.IndexCorrespondence

/-- info: 'Navier.Grid3.MomentumStencil.expected_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.expected_correspondence

/-- info: 'Navier.Grid3.MomentumStencil.new_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.new_out_of_range

/-- info: 'Navier.Grid3.MomentumStencil.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.new_spec

/-- info: 'Navier.Grid3.MomentumStencil.new_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.new_correspondence

/-- info: 'Navier.Grid3.MomentumStencil.successful_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.successful_exact

/-- info: 'Navier.Grid3.MomentumStencil.new_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.new_refusal_iff

/-- info: 'Navier.Grid3.MomentumStencil.getters_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.getters_retain

/-- info: 'Navier.Grid3.MomentumStencil.correspondence_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.correspondence_bounds

/-- info: 'Navier.Grid3.MomentumStencil.correspondence_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.correspondence_roundtrip

/-- info: 'Navier.Grid3.MomentumStencil.correspondence_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumStencil.correspondence_neighbors
