import Navier.Channel3.CenteredCoordinates
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Product views of the actual compact cell and face codecs. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PressureCoordinates

open FaceTable CenteredIncidence
noncomputable section

abbrev Product (grid : ChannelLayout3) := Fin (nx grid) × (Fin (ny grid) × Fin (nz grid))
abbrev NormalProduct (grid : ChannelLayout3) := Fin (nx grid) × (Fin (ny grid - 1) × Fin (nz grid))

def reverseProduct (a b c : Nat) : Fin a × (Fin b × Fin c) ≃ (Fin c × Fin b) × Fin a where
  toFun p := ((p.2.2, p.2.1), p.1)
  invFun p := (p.2, p.1.2, p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def packed (a b c : Nat) : Fin a × (Fin b × Fin c) ≃ Fin (a * b * c) :=
  (((reverseProduct a b c).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans
    finProdFinEquiv).trans (finCongr (by ring))

@[simp] theorem packed_val (a b c : Nat) (p : Fin a × (Fin b × Fin c)) :
    (packed a b c p).val = p.1.val + a * (p.2.1.val + b * p.2.2.val) := rfl

def cellEquiv (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    Product grid ≃ Cells grid :=
  (packed (nx grid) (ny grid) (nz grid)).trans (finCongr admitted.cells_exact.symm)

def flatten (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (p : Product grid) : Cells grid := cellEquiv grid admitted p

@[simp] theorem flatten_val (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (p : Product grid) : (flatten grid admitted p).val =
      p.1.val + nx grid * (p.2.1.val + ny grid * p.2.2.val) := rfl

def triple (grid : ChannelLayout3) (p : Product grid) : Triple :=
  Std.Array.make 3#usize [wordOfFin (component grid.shape 0) p.1,
    wordOfFin (component grid.shape 1) p.2.1, wordOfFin (component grid.shape 2) p.2.2]

theorem triple_values (grid : ChannelLayout3) (p : Product grid) :
    (component (triple grid p) 0).val = p.1.val ∧
      (component (triple grid p) 1).val = p.2.1.val ∧
      (component (triple grid p) 2).val = p.2.2.val := by
  simp [triple, component, Std.Array.make, wordOfFin_val]

theorem flatten_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (p : Product grid) : ChannelLayout3.cell_index grid (triple grid p) =
      ok (some (wordOfFin grid.cells (flatten grid admitted p))) := by
  obtain ⟨x, y, z⟩ := triple_values grid p
  obtain ⟨word, called, value, _⟩ := cell_index_spec grid admitted (triple grid p)
    ⟨by simpa only [x] using p.1.isLt, by simpa only [y] using p.2.1.isLt,
      by simpa only [z] using p.2.2.isLt⟩
  have same : word = wordOfFin grid.cells (flatten grid admitted p) := by
    apply UScalar.eq_of_val_eq
    simp only [value, encode, x, y, z, wordOfFin_val, flatten_val]
  simpa only [same] using called

theorem flatten_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (p : Product grid) : pointAt grid (flatten grid admitted p).val = ⟨p.1.val, p.2.1.val, p.2.2.val⟩ := by
  change pointAt grid (encodePoint grid ⟨p.1.val, p.2.1.val, p.2.2.val⟩) = _
  exact pointAt_encode grid admitted _ ⟨p.1.isLt, p.2.1.isLt, p.2.2.isLt⟩

theorem cell_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (f : Cells grid → ℝ) : ∑ cell, f cell =
      ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid), f (flatten grid admitted (x, y, z)) := by
  simpa only [Fintype.sum_prod_type, flatten] using (Equiv.sum_comp (cellEquiv grid admitted) f).symm

abbrev Blocks (grid : ChannelLayout3) := (Cells grid ⊕ Fin grid.normal_faces.val) ⊕ Cells grid

def blockEquiv (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) : Blocks grid ≃ Faces grid :=
  (((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr admitted.faces_exact.symm))

def faceX (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) : Faces grid :=
  blockEquiv grid admitted (.inl (.inl cell))

def faceY (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (slot : Fin grid.normal_faces.val) : Faces grid :=
  blockEquiv grid admitted (.inl (.inr slot))

def faceZ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) : Faces grid :=
  blockEquiv grid admitted (.inr cell)

@[simp] theorem faceX_val (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) :
    (faceX grid admitted cell).val = cell.val := rfl

@[simp] theorem faceY_val (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (slot : Fin grid.normal_faces.val) :
    (faceY grid admitted slot).val = grid.cells.val + slot.val := rfl

@[simp] theorem faceZ_val (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) :
    (faceZ grid admitted cell).val = grid.cells.val + grid.normal_faces.val + cell.val := rfl

def normalEquiv (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    NormalProduct grid ≃ Fin grid.normal_faces.val :=
  (packed (nx grid) (ny grid - 1) (nz grid)).trans (finCongr admitted.normal_exact.symm)

def normalFace (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : NormalProduct grid) : Faces grid :=
  faceY grid admitted (normalEquiv grid admitted p)

theorem face_sum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (f : Faces grid → ℝ) :
    (∑ face, f face) = (∑ cell, f (faceX grid admitted cell)) +
      (∑ x : Fin (nx grid), ∑ y : Fin (ny grid - 1), ∑ z : Fin (nz grid), f (normalFace grid admitted (x, y, z))) +
      ∑ cell, f (faceZ grid admitted cell) := by
  have blocks := (Equiv.sum_comp (blockEquiv grid admitted) f).symm
  simp only [Fintype.sum_sum_type] at blocks
  rw [blocks]
  congr 1
  congr 1
  simpa only [Fintype.sum_prod_type, normalFace, faceY] using
    (Equiv.sum_comp (normalEquiv grid admitted) (fun slot => f (faceY grid admitted slot))).symm

theorem faceX_axis_tail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) :
    axis grid admitted (faceX grid admitted cell) = .X ∧ tail grid admitted (faceX grid admitted cell) = cell := by
  have block := block_description grid admitted (faceX grid admitted cell)
  simp only [faceX_val, componentAt, tailAt, cell.isLt, ↓reduceIte] at block
  exact ⟨block.1, Fin.ext block.2⟩

theorem faceZ_axis_tail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) :
    axis grid admitted (faceZ grid admitted cell) = .Z ∧ tail grid admitted (faceZ grid admitted cell) = cell := by
  have block := block_description grid admitted (faceZ grid admitted cell)
  have first : ¬grid.cells.val + grid.normal_faces.val + cell.val < grid.cells.val := by omega
  have second : ¬grid.cells.val + grid.normal_faces.val + cell.val < grid.cells.val + grid.normal_faces.val := by omega
  simp only [faceZ_val, componentAt, tailAt, first, second, ↓reduceIte] at block
  exact ⟨block.1, Fin.ext (by omega)⟩

def normalTail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : NormalProduct grid) : Cells grid :=
  flatten grid admitted (p.1, ⟨p.2.1.val, by have := p.2.1.isLt; omega⟩, p.2.2)

def normalHead (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : NormalProduct grid) : Cells grid :=
  flatten grid admitted (p.1, ⟨p.2.1.val + 1, by have := p.2.1.isLt; omega⟩, p.2.2)

theorem normal_axis_tail (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : NormalProduct grid) :
    axis grid admitted (normalFace grid admitted p) = .Y ∧
      tail grid admitted (normalFace grid admitted p) = normalTail grid admitted p := by
  have slot : (normalEquiv grid admitted p).val = p.1.val + nx grid * (p.2.1.val + (ny grid - 1) * p.2.2.val) := rfl
  have lower : grid.cells.val ≤ (normalFace grid admitted p).val := by simp only [normalFace, faceY_val]; omega
  have upper : (normalFace grid admitted p).val < grid.cells.val + grid.normal_faces.val := by
    simp only [normalFace, faceY_val]; exact Nat.add_lt_add_left (normalEquiv grid admitted p).isLt _
  have digits := encode_decode (nx grid) (ny grid - 1) p.1.val p.2.1.val p.2.2.val
    (by have := admitted.nx_min; omega) (by have := p.2.1.isLt; omega) p.1.isLt p.2.1.isLt
  obtain ⟨record, called, component_value, _, tail_value, _⟩ := face_y_spec grid admitted
    (wordOfFin grid.faces (normalFace grid admitted p))
    (by simpa only [wordOfFin_val] using lower) (by simpa only [wordOfFin_val] using upper)
  have selected := decoded_eq_of_source grid admitted (normalFace grid admitted p) record called
  refine ⟨by simpa only [axis, selected] using component_value, ?_⟩
  apply Fin.ext
  change (decoded grid admitted (normalFace grid admitted p)).tail.val = _
  rw [selected]
  simpa only [wordOfFin_val, normalFace, faceY_val, Nat.add_sub_cancel_left,
    slot, normalTail, flatten_val, digits.1, digits.2.1, digits.2.2] using tail_value

theorem normal_head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : NormalProduct grid) :
    head grid admitted (normalFace grid admitted p) = normalHead grid admitted p := by
  apply Fin.ext
  apply pointAt_injective grid
  rw [finite_head_point, (normal_axis_tail grid admitted p).1, (normal_axis_tail grid admitted p).2]
  simp only [normalTail, normalHead, flatten_point, advance]

def nextX (grid : ChannelLayout3) (p : Product grid) : Product grid := (finRotate (nx grid) p.1, p.2)
def nextZ (grid : ChannelLayout3) (p : Product grid) : Product grid := (p.1, p.2.1, finRotate (nz grid) p.2.2)

theorem rotate_val {count : Nat} (i : Fin count) :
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

theorem faceX_head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : Product grid) :
    head grid admitted (faceX grid admitted (flatten grid admitted p)) = flatten grid admitted (nextX grid p) := by
  apply Fin.ext
  apply pointAt_injective grid
  rw [finite_head_point, (faceX_axis_tail grid admitted _).1, (faceX_axis_tail grid admitted _).2]
  simp only [flatten_point, advance, nextX, rotate_val]

theorem faceZ_head (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : Product grid) :
    head grid admitted (faceZ grid admitted (flatten grid admitted p)) = flatten grid admitted (nextZ grid p) := by
  apply Fin.ext
  apply pointAt_injective grid
  rw [finite_head_point, (faceZ_axis_tail grid admitted _).1, (faceZ_axis_tail grid admitted _).2]
  simp only [flatten_point, advance, nextZ, rotate_val]

end
end Navier.Channel3.Certificate.PressureCoordinates
