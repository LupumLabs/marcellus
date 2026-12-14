import Navier.Grid3.Admission
import Navier.Semantics.CartesianProjection

/-!
Finite interpretation of the verified `Layout3` calls. Coefficients and a common
volume weight are explicit exact-real inputs. The public `Grid3.faces` iterator,
floating coefficient/geometry interpretation, and pressure uniqueness are outside
this module.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open Finset
open scoped NNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.FaceTable

noncomputable section

abbrev Cells (grid : Layout3) := Fin grid.cells.val
abbrev Faces (grid : Layout3) := Fin grid.faces.val

theorem cells_positive (grid : Layout3) (admitted : AdmittedIntegerLayout grid) :
    0 < grid.cells.val := by
  rw [admitted.cells_exact]
  exact Nat.mul_pos (Nat.mul_pos (by have := admitted.nx_min; omega)
    (by have := admitted.ny_min; omega)) (by have := admitted.nz_min; omega)

theorem faces_exact (grid : Layout3) (admitted : AdmittedIntegerLayout grid) :
    grid.faces.val = 3 * grid.cells.val := admitted.faces_exact

/-- A bounded finite index becomes the identical machine word. -/
def wordOfFin (bound : Usize) (index : Fin bound.val) : Usize :=
  Usize.ofNatCore index.val (Nat.lt_trans index.isLt (UScalar.hBounds bound))

theorem wordOfFin_val (bound : Usize) (index : Fin bound.val) :
    (wordOfFin bound index).val = index.val := by
  simp only [wordOfFin, Usize.ofNatCore, UScalar.ofNatCore_val_eq]

private theorem wordOfFin_injective (bound : Usize) : Function.Injective (wordOfFin bound) := by
  intro left right same
  apply Fin.ext
  simpa only [wordOfFin_val] using congrArg UScalar.val same

def axisOf : Fin 3 → Axis3 :=
  Fin.cases Axis3.X (Fin.cases Axis3.Y (fun _ => Axis3.Z))

def axisPosition (axis : Axis3) : Fin 3 :=
  ⟨axisNumber axis, by cases axis <;> decide⟩

theorem axisNumber_axisOf (index : Fin 3) : axisNumber (axisOf index) = index.val := by
  fin_cases index <;> rfl

theorem axisOf_position (axis : Axis3) : axisOf (axisPosition axis) = axis := by
  cases axis <;> rfl

/-- Quotient/remainder decoding is the inverse of the source face index. -/
def decode (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) :
    Fin 3 × Cells grid :=
  (⟨face.val / grid.cells.val, (Nat.div_lt_iff_lt_mul (cells_positive grid admitted)).mpr
      (by simpa only [admitted.faces_exact, Nat.mul_comm] using face.isLt)⟩,
   ⟨face.val % grid.cells.val, Nat.mod_lt _ (cells_positive grid admitted)⟩)

def encode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (entry : Fin 3 × Cells grid) : Faces grid :=
  ⟨entry.1.val * grid.cells.val + entry.2.val, by
    rw [admitted.faces_exact]
    calc
      entry.1.val * grid.cells.val + entry.2.val <
          entry.1.val * grid.cells.val + grid.cells.val := Nat.add_lt_add_left entry.2.isLt _
      _ = (entry.1.val + 1) * grid.cells.val := by ring
      _ ≤ 3 * grid.cells.val := Nat.mul_le_mul_right _ (by have := entry.1.isLt; omega)⟩

theorem encode_val (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (entry : Fin 3 × Cells grid) :
    (encode grid admitted entry).val = entry.1.val * grid.cells.val + entry.2.val := rfl

theorem decode_encode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (entry : Fin 3 × Cells grid) : decode grid admitted (encode grid admitted entry) = entry := by
  apply Prod.ext
  · apply Fin.ext
    change (entry.1.val * grid.cells.val + entry.2.val) / grid.cells.val = entry.1.val
    rw [Nat.mul_comm entry.1.val, Nat.mul_add_div (cells_positive grid admitted),
      Nat.div_eq_of_lt entry.2.isLt, Nat.add_zero]
  · apply Fin.ext
    change (entry.1.val * grid.cells.val + entry.2.val) % grid.cells.val = entry.2.val
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt entry.2.isLt]

theorem encode_decode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : encode grid admitted (decode grid admitted face) = face := by
  apply Fin.ext
  change face.val / grid.cells.val * grid.cells.val + face.val % grid.cells.val = face.val
  simpa only [Nat.mul_comm] using Nat.div_add_mod face.val grid.cells.val

def equivalence (grid : Layout3) (admitted : AdmittedIntegerLayout grid) :
    Faces grid ≃ Fin 3 × Cells grid where
  toFun := decode grid admitted
  invFun := encode grid admitted
  left_inv := encode_decode grid admitted
  right_inv := decode_encode grid admitted

/-- Exact component-block order, including both block endpoints. -/
theorem component_order (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (component : Fin 3) :
    (decode grid admitted face).1 = component ↔
      component.val * grid.cells.val ≤ face.val ∧
      face.val < (component.val + 1) * grid.cells.val := by
  have positive := cells_positive grid admitted
  constructor
  · intro same
    have quotient : face.val / grid.cells.val = component.val := congrArg Fin.val same
    have lower := Nat.div_mul_le_self face.val grid.cells.val
    have upper := (Nat.div_lt_iff_lt_mul positive).mp (by rw [quotient]; omega :
      face.val / grid.cells.val < component.val + 1)
    exact ⟨by simpa only [quotient] using lower, upper⟩
  · rintro ⟨lower, upper⟩
    apply Fin.ext
    change face.val / grid.cells.val = component.val
    have below := (Nat.div_lt_iff_lt_mul positive).mpr upper
    have above := (Nat.le_div_iff_mul_le positive).mpr lower
    omega

private theorem neighbor_exists (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (cell : Cells grid) :
    ∃ next : Cells grid, Layout3.neighbor grid (wordOfFin grid.cells cell) axis forward =
      ok (some (wordOfFin grid.cells next)) := by
  obtain ⟨_, _, neighbor, _, _, called, _, _, _, _, inside⟩ :=
    neighbor_spec grid admitted (wordOfFin grid.cells cell) axis forward
      (by simpa only [wordOfFin_val] using cell.isLt)
  let next : Cells grid := ⟨neighbor.val, inside⟩
  have same : wordOfFin grid.cells next = neighbor := by
    apply UScalar.eq_of_val_eq
    simp only [wordOfFin_val]
    rfl
  exact ⟨next, by simpa only [same] using called⟩

/-- Selected from a proved successful actual source call, with no default. -/
def neighbor (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (cell : Cells grid) : Cells grid :=
  Classical.choose (neighbor_exists grid admitted axis forward cell)

theorem neighbor_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (cell : Cells grid) :
    Layout3.neighbor grid (wordOfFin grid.cells cell) axis forward =
      ok (some (wordOfFin grid.cells (neighbor grid admitted axis forward cell))) :=
  Classical.choose_spec (neighbor_exists grid admitted axis forward cell)

theorem neighbor_reverse (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (cell : Cells grid) :
    neighbor grid admitted axis (!forward) (neighbor grid admitted axis forward cell) = cell := by
  obtain ⟨next, first, second, _⟩ := neighbor_reverse_spec grid admitted
    (wordOfFin grid.cells cell) axis forward (by simpa only [wordOfFin_val] using cell.isLt)
  have selected : next = wordOfFin grid.cells (neighbor grid admitted axis forward cell) := by
    exact Option.some.inj (Result.ok.inj (first.symm.trans (neighbor_source grid admitted axis forward cell)))
  rw [selected] at second
  have returned := neighbor_source grid admitted axis (!forward)
    (neighbor grid admitted axis forward cell)
  apply wordOfFin_injective grid.cells
  exact Option.some.inj (Result.ok.inj (returned.symm.trans second))

def neighborEquivalence (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) : Cells grid ≃ Cells grid where
  toFun := neighbor grid admitted axis true
  invFun := neighbor grid admitted axis false
  left_inv := neighbor_reverse grid admitted axis true
  right_inv := neighbor_reverse grid admitted axis false

theorem neighbor_ne_self (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (cell : Cells grid) : neighbor grid admitted axis true cell ≠ cell := by
  intro fixed
  obtain ⟨before, after, next, decoded, _, called, next_decoded, _, changed, _, _⟩ :=
    neighbor_spec grid admitted (wordOfFin grid.cells cell) axis true
      (by simpa only [wordOfFin_val] using cell.isLt)
  have selected := neighbor_source grid admitted axis true cell
  rw [fixed] at selected
  have next_same : next = wordOfFin grid.cells cell :=
    Option.some.inj (Result.ok.inj (called.symm.trans selected))
  rw [next_same] at next_decoded
  have after_same : after = before :=
    Option.some.inj (Result.ok.inj (next_decoded.symm.trans decoded))
  subst after
  have position_inside : axisNumber axis < 3 := by cases axis <;> decide
  have count_min : 3 ≤ (component grid.shape (axisNumber axis)).val := by
    cases axis
    · exact admitted.nx_min
    · exact admitted.ny_min
    · exact admitted.nz_min
  have digit_fixed := changed (axisNumber axis) position_inside
  simp only [periodicDigit, ↓reduceIte] at digit_fixed
  split at digit_fixed <;> omega

def axis (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Axis3 :=
  axisOf (decode grid admitted face).1

def tail (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Cells grid :=
  (decode grid admitted face).2

def head (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (face : Faces grid) : Cells grid :=
  neighbor grid admitted (axis grid admitted face) true (tail grid admitted face)

/-- Each decoded face word is returned by its actual production face-index call. -/
theorem face_index_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) :
    Layout3.face_index grid (wordOfFin grid.cells (tail grid admitted face))
      (axis grid admitted face) = ok (some (wordOfFin grid.faces face)) := by
  obtain ⟨word, called, value, _⟩ := face_index_spec grid admitted
    (wordOfFin grid.cells (tail grid admitted face)) (axis grid admitted face)
    (by simpa only [wordOfFin_val] using (tail grid admitted face).isLt)
  have restored := congrArg Fin.val (encode_decode grid admitted face)
  have same : word = wordOfFin grid.faces face := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    simp only [axis, tail, wordOfFin_val, axisNumber_axisOf] at value
    exact value.trans restored
  simpa only [same] using called

/-- Each head word is returned by the actual forward production-neighbor call. -/
theorem head_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) :
    Layout3.neighbor grid (wordOfFin grid.cells (tail grid admitted face))
      (axis grid admitted face) true = ok (some (wordOfFin grid.cells (head grid admitted face))) :=
  neighbor_source grid admitted (axis grid admitted face) true (tail grid admitted face)

theorem head_ne_tail (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : head grid admitted face ≠ tail grid admitted face :=
  neighbor_ne_self grid admitted (axis grid admitted face) (tail grid admitted face)

/-- Only topology is source-derived; exact-real inverse spacings remain explicit. -/
def model (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    Semantics.CartesianProjection.Model grid.cells.val grid.faces.val where
  tail := tail grid admitted
  head := head grid admitted
  inverseSpacing := fun face => c (axis grid admitted face)

theorem model_pairing (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (u : Faces grid → ℝ) :
    ∑ i, p i * (model grid admitted c).divergence u i =
      -(∑ f, (model grid admitted c).gradient p f * u f) :=
  (model grid admitted c).pairing p u

theorem model_divergence_total (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    ∑ i, (model grid admitted c).divergence u i = 0 :=
  (model grid admitted c).divergence_total u

theorem model_laplacian_energy (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) :
    ∑ i, p i * (model grid admitted c).laplacian p i =
      ∑ f, (model grid admitted c).gradient p f ^ 2 :=
  (model grid admitted c).laplacian_energy p

theorem model_laplacian_nonnegative (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) :
    0 ≤ ∑ i, p i * (model grid admitted c).laplacian p i :=
  (model grid admitted c).laplacian_nonnegative p

/-- A common positive cell/face weight preserves the exact adjoint identity. -/
theorem volume_pairing (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (w : ℝ) (_positive : 0 < w)
    (p : Cells grid → ℝ) (u : Faces grid → ℝ) :
    w * (∑ i, p i * (model grid admitted c).divergence u i) =
      -(w * (∑ f, (model grid admitted c).gradient p f * u f)) := by
  rw [model_pairing]
  ring

/-- Constructor success supplies the premise for the source-derived model. -/
theorem constructor_to_model (shape : Triple) (shape_admitted : ShapeAdmitted shape)
    (c : Axis3 → ℝ≥0) :
    ∃ grid : Layout3, ∃ admitted : AdmittedIntegerLayout grid,
      Layout3.new shape = ok (some grid) ∧ grid.shape = shape ∧
      ∀ face : Faces grid,
        (model grid admitted c).inverseSpacing face = c (axis grid admitted face) ∧
        Layout3.face_index grid (wordOfFin grid.cells ((model grid admitted c).tail face))
          (axis grid admitted face) = ok (some (wordOfFin grid.faces face)) ∧
        Layout3.neighbor grid (wordOfFin grid.cells ((model grid admitted c).tail face))
          (axis grid admitted face) true =
          ok (some (wordOfFin grid.cells ((model grid admitted c).head face))) := by
  obtain ⟨grid, called, shape_same, admitted⟩ := layout_new_spec shape shape_admitted
  refine ⟨grid, admitted, called, shape_same, ?_⟩
  intro face
  exact ⟨rfl, face_index_source grid admitted face, head_source grid admitted face⟩

private theorem noncubic_neighbor_source (axis : Axis3) :
    Layout3.neighbor noncubicLayout 59#usize axis true =
      ok (some (match axis with | .X => 57#usize | .Y => 50#usize | .Z => 11#usize)) := by
  have inside : (59#usize).val < noncubicLayout.cells.val := by norm_num [noncubicLayout]
  obtain ⟨before, after, next, decoded, _, called, _, _, changed, value, _⟩ :=
    neighbor_spec noncubicLayout noncubic_layout_admitted 59#usize axis true inside
  obtain ⟨digits, digits_decoded, cx, cy, cz, _⟩ :=
    coordinates_spec noncubicLayout noncubic_layout_admitted 59#usize inside
  have same : digits = before := Option.some.inj (Result.ok.inj (digits_decoded.symm.trans decoded))
  subst digits
  norm_num [noncubicLayout, nx, ny, nz, component, Std.Array.make] at cx cy cz
  replace cx : (component before 0).val = 2 := by
    simpa only [component, getElem!_pos before.val 0 (by simp)] using cx
  replace cy : (component before 1).val = 3 := by
    simpa only [component, getElem!_pos before.val 1 (by simp)] using cy
  replace cz : (component before 2).val = 4 := by
    simpa only [component, getElem!_pos before.val 2 (by simp)] using cz
  have ax := changed 0 (by decide)
  have ay := changed 1 (by decide)
  have az := changed 2 (by decide)
  cases axis
  all_goals
    simp only [axisNumber, ↓reduceIte, cx, cy, cz] at ax ay az
    norm_num [periodicDigit, noncubicLayout, component, Std.Array.make] at ax ay az
    have next_value := value
    rw [Navier.Grid3.encode] at next_value
    norm_num [nx, ny, noncubicLayout, component, Std.Array.make] at next_value
    rw [ax, ay, az] at next_value
    norm_num at next_value
    rw [called]
    apply congrArg (fun word : Usize => (ok (some word) : Result (Option Usize)))
    apply UScalar.eq_of_val_eq
    simpa only [UScalar.ofNatCore_val_eq] using next_value

def noncubicSeam : Faces noncubicLayout := ⟨179, by norm_num [noncubicLayout]⟩

/-- The last Z face crosses the noncubic periodic seam, through both source calls. -/
theorem noncubic_seam :
    Layout3.new noncubicLayout.shape = ok (some noncubicLayout) ∧
    axis noncubicLayout noncubic_layout_admitted noncubicSeam = Axis3.Z ∧
    (tail noncubicLayout noncubic_layout_admitted noncubicSeam).val = 59 ∧
    (head noncubicLayout noncubic_layout_admitted noncubicSeam).val = 11 ∧
    Layout3.face_index noncubicLayout 59#usize Axis3.Z = ok (some 179#usize) ∧
    Layout3.neighbor noncubicLayout 59#usize Axis3.Z true = ok (some 11#usize) := by
  have axis_same : axis noncubicLayout noncubic_layout_admitted noncubicSeam = Axis3.Z := rfl
  have tail_same : wordOfFin noncubicLayout.cells
      (tail noncubicLayout noncubic_layout_admitted noncubicSeam) = 59#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have face_same : wordOfFin noncubicLayout.faces noncubicSeam = 179#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have indexed := face_index_source noncubicLayout noncubic_layout_admitted noncubicSeam
  rw [tail_same, axis_same, face_same] at indexed
  have selected := head_source noncubicLayout noncubic_layout_admitted noncubicSeam
  rw [tail_same, axis_same] at selected
  have head_same := Option.some.inj (Result.ok.inj (selected.symm.trans (noncubic_neighbor_source Axis3.Z)))
  have head_value := congrArg UScalar.val head_same
  simp only [wordOfFin_val, UScalar.ofNatCore_val_eq] at head_value
  exact ⟨noncubic_layout_constructed, axis_same, rfl, head_value, indexed, (noncubic_neighbor_source Axis3.Z)⟩

def noncubicSeamX : Faces noncubicLayout := ⟨59, by norm_num [noncubicLayout]⟩

theorem noncubic_x_seam :
    axis noncubicLayout noncubic_layout_admitted noncubicSeamX = Axis3.X ∧
    (tail noncubicLayout noncubic_layout_admitted noncubicSeamX).val = 59 ∧
    (head noncubicLayout noncubic_layout_admitted noncubicSeamX).val = 57 ∧
    Layout3.face_index noncubicLayout 59#usize Axis3.X = ok (some 59#usize) ∧
    Layout3.neighbor noncubicLayout 59#usize Axis3.X true = ok (some 57#usize) := by
  have axis_same : axis noncubicLayout noncubic_layout_admitted noncubicSeamX = Axis3.X := rfl
  have tail_same : wordOfFin noncubicLayout.cells
      (tail noncubicLayout noncubic_layout_admitted noncubicSeamX) = 59#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have face_same : wordOfFin noncubicLayout.faces noncubicSeamX = 59#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have indexed := face_index_source noncubicLayout noncubic_layout_admitted noncubicSeamX
  rw [tail_same, axis_same, face_same] at indexed
  have selected := head_source noncubicLayout noncubic_layout_admitted noncubicSeamX
  rw [tail_same, axis_same] at selected
  have head_same := Option.some.inj (Result.ok.inj (selected.symm.trans (noncubic_neighbor_source Axis3.X)))
  have head_value := congrArg UScalar.val head_same
  simp only [wordOfFin_val, UScalar.ofNatCore_val_eq] at head_value
  exact ⟨axis_same, rfl, head_value, indexed, noncubic_neighbor_source Axis3.X⟩

def noncubicSeamY : Faces noncubicLayout := ⟨119, by norm_num [noncubicLayout]⟩

theorem noncubic_y_seam :
    axis noncubicLayout noncubic_layout_admitted noncubicSeamY = Axis3.Y ∧
    (tail noncubicLayout noncubic_layout_admitted noncubicSeamY).val = 59 ∧
    (head noncubicLayout noncubic_layout_admitted noncubicSeamY).val = 50 ∧
    Layout3.face_index noncubicLayout 59#usize Axis3.Y = ok (some 119#usize) ∧
    Layout3.neighbor noncubicLayout 59#usize Axis3.Y true = ok (some 50#usize) := by
  have axis_same : axis noncubicLayout noncubic_layout_admitted noncubicSeamY = Axis3.Y := rfl
  have tail_same : wordOfFin noncubicLayout.cells
      (tail noncubicLayout noncubic_layout_admitted noncubicSeamY) = 59#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have face_same : wordOfFin noncubicLayout.faces noncubicSeamY = 119#usize := by
    apply UScalar.eq_of_val_eq
    rw [wordOfFin_val]
    rfl
  have indexed := face_index_source noncubicLayout noncubic_layout_admitted noncubicSeamY
  rw [tail_same, axis_same, face_same] at indexed
  have selected := head_source noncubicLayout noncubic_layout_admitted noncubicSeamY
  rw [tail_same, axis_same] at selected
  have head_same := Option.some.inj (Result.ok.inj (selected.symm.trans (noncubic_neighbor_source Axis3.Y)))
  have head_value := congrArg UScalar.val head_same
  simp only [wordOfFin_val, UScalar.ofNatCore_val_eq] at head_value
  exact ⟨axis_same, rfl, head_value, indexed, noncubic_neighbor_source Axis3.Y⟩

/-- info: 'Navier.Grid3.FaceTable.cells_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.cells_positive

/-- info: 'Navier.Grid3.FaceTable.faces_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.faces_exact

/-- info: 'Navier.Grid3.FaceTable.wordOfFin_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.wordOfFin_val

/-- info: 'Navier.Grid3.FaceTable.axisNumber_axisOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.axisNumber_axisOf

/-- info: 'Navier.Grid3.FaceTable.axisOf_position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.axisOf_position

/-- info: 'Navier.Grid3.FaceTable.encode_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.encode_val

/-- info: 'Navier.Grid3.FaceTable.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.decode_encode

/-- info: 'Navier.Grid3.FaceTable.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.encode_decode

/-- info: 'Navier.Grid3.FaceTable.component_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.component_order

/-- info: 'Navier.Grid3.FaceTable.neighbor_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.neighbor_source

/-- info: 'Navier.Grid3.FaceTable.neighbor_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.neighbor_reverse

/-- info: 'Navier.Grid3.FaceTable.neighbor_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.neighbor_ne_self

/-- info: 'Navier.Grid3.FaceTable.face_index_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.face_index_source

/-- info: 'Navier.Grid3.FaceTable.head_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.head_source

/-- info: 'Navier.Grid3.FaceTable.head_ne_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.head_ne_tail

/-- info: 'Navier.Grid3.FaceTable.model_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.model_pairing

/-- info: 'Navier.Grid3.FaceTable.model_divergence_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.model_divergence_total

/-- info: 'Navier.Grid3.FaceTable.model_laplacian_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.model_laplacian_energy

/-- info: 'Navier.Grid3.FaceTable.model_laplacian_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.model_laplacian_nonnegative

/-- info: 'Navier.Grid3.FaceTable.volume_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.volume_pairing

/-- info: 'Navier.Grid3.FaceTable.constructor_to_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.constructor_to_model

/-- info: 'Navier.Grid3.FaceTable.noncubic_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.noncubic_seam

/-- info: 'Navier.Grid3.FaceTable.noncubic_x_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.noncubic_x_seam

/-- info: 'Navier.Grid3.FaceTable.noncubic_y_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.noncubic_y_seam

/-- info: 'Navier.Grid3.FaceTable.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.equivalence

/-- info: 'Navier.Grid3.FaceTable.neighborEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.neighborEquivalence

/-- info: 'Navier.Grid3.FaceTable.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.FaceTable.model

end
end Navier.Grid3.FaceTable
