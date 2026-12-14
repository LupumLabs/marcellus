import Navier.HangingFaceFlux.MeshOrthogonality

/-! A single interior split of a twice-refined square quadtree. -/

open Set
open scoped Function

namespace Navier.HangingFaceFlux.FrozenTrace

noncomputable section

/-- Half-open squares partition the volume. Their closures carry traces. -/
structure Square where
  left : ℝ
  bottom : ℝ
  side : ℝ
  side_pos : 0 < side

namespace Square

def right (s : Square) : ℝ := s.left + s.side
def top (s : Square) : ℝ := s.bottom + s.side
def cell (s : Square) : Set ℂ := Ioc s.left s.right ×ℂ Ioc s.bottom s.top
def closed (s : Square) : Set ℂ := Icc s.left s.right ×ℂ Icc s.bottom s.top
def interior (s : Square) : Set ℂ := Ioo s.left s.right ×ℂ Ioo s.bottom s.top

/-- The right edge of the first cell and left edge of the second overlap in positive length. -/
def verticalFace (a b : Square) : Prop :=
  a.right = b.left ∧ max a.bottom b.bottom < min a.top b.top

/-- The top edge of the first cell and bottom edge of the second overlap in positive length. -/
def horizontalFace (a b : Square) : Prop :=
  a.top = b.bottom ∧ max a.left b.left < min a.right b.right

end Square

abbrev OldLeaf := Fin 4 × Fin 4
abbrev Child := Fin 2 × Fin 2

def parent : OldLeaf := (1, 1)

/-- The marked parent is replaced, so an overlapping parent cannot be a refined leaf. -/
abbrev Leaf := {c : OldLeaf // c ≠ parent} ⊕ Child

def root : Square := ⟨0, 0, 4, by norm_num⟩
def oldSquare (c : OldLeaf) : Square := ⟨c.1.val, c.2.val, 1, by norm_num⟩
def childSquare (c : Child) : Square :=
  ⟨1 + (c.1.val : ℝ) / 2, 1 + (c.2.val : ℝ) / 2, 1 / 2, by norm_num⟩

def square : Leaf → Square
  | .inl c => oldSquare c
  | .inr c => childSquare c

def level : Leaf → ℕ
  | .inl _ => 2
  | .inr _ => 3

def oldOwner : Leaf → OldLeaf
  | .inl c => c
  | .inr _ => parent

def oldGrid : RectGrid 3 3 where
  x i := i.val
  y i := i.val
  x_strict _ _ h := (Nat.cast_lt (α := ℝ)).mpr h
  y_strict _ _ h := (Nat.cast_lt (α := ℝ)).mpr h

def childGrid : RectGrid 1 1 where
  x i := 1 + (i.val : ℝ) / 2
  y i := 1 + (i.val : ℝ) / 2
  x_strict _ _ h := by
    have hh := Nat.cast_lt (α := ℝ).mpr h
    linarith
  y_strict _ _ h := by
    have hh := Nat.cast_lt (α := ℝ).mpr h
    linarith

private theorem old_cell (c : OldLeaf) : (oldSquare c).cell = oldGrid.cell c := by
  simp [Square.cell, Square.right, Square.top, oldSquare, oldGrid, RectGrid.cell,
    RectGrid.xLower, RectGrid.xUpper, RectGrid.yLower, RectGrid.yUpper]

theorem child_cell (c : Child) : (childSquare c).cell = childGrid.cell c := by
  simp only [Square.cell, Square.right, Square.top, childSquare, childGrid, RectGrid.cell,
    RectGrid.xLower, RectGrid.xUpper, RectGrid.yLower, RectGrid.yUpper, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem old_partition : (⋃ c, (oldSquare c).cell) = root.cell := by
  simp only [old_cell]
  rw [oldGrid.iUnion_cell_eq]
  norm_num [oldGrid, root, Square.cell, Square.right, Square.top]

theorem children_partition : (⋃ c, (childSquare c).cell) = (oldSquare parent).cell := by
  simp only [child_cell]
  rw [childGrid.iUnion_cell_eq]
  norm_num [childGrid, oldSquare, parent, Square.cell, Square.right, Square.top]

private theorem child_subset_parent (c : Child) : (childSquare c).cell ⊆ (oldSquare parent).cell :=
  children_partition ▸ subset_iUnion (fun c => (childSquare c).cell) c

theorem cell_subset_owner (c : Leaf) : (square c).cell ⊆ (oldSquare (oldOwner c)).cell := by
  cases c with
  | inl c => exact Subset.rfl
  | inr c => exact child_subset_parent c

theorem refined_partition : (⋃ c, (square c).cell) = root.cell := by
  ext z
  rw [← old_partition]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c, hz⟩
    exact ⟨oldOwner c, cell_subset_owner c hz⟩
  · rintro ⟨c, hz⟩
    by_cases h : c = parent
    · subst c
      rw [← children_partition] at hz
      obtain ⟨c, hc⟩ := mem_iUnion.mp hz
      exact ⟨.inr c, hc⟩
    · exact ⟨.inl ⟨c, h⟩, hz⟩

theorem refined_disjoint : Pairwise (Disjoint on fun c => (square c).cell) := by
  intro a b hab
  by_cases h : oldOwner a = oldOwner b
  · cases a with
    | inl a =>
      cases b with
      | inl b => exact (hab (congrArg Sum.inl (Subtype.ext h))).elim
      | inr b => exact (a.property h).elim
    | inr a =>
      cases b with
      | inl b => exact (b.property h.symm).elim
      | inr b =>
        change Disjoint (childSquare a).cell (childSquare b).cell
        simp only [child_cell]
        exact childGrid.disjoint_cells (fun eq => hab (congrArg Sum.inr eq))
  · have hd : Disjoint (oldSquare (oldOwner a)).cell (oldSquare (oldOwner b)).cell := by
      simp only [old_cell]
      exact oldGrid.disjoint_cells h
    exact hd.mono (cell_subset_owner a) (cell_subset_owner b)

/-- Each leaf is one square of its stated dyadic level in the root. -/
theorem dyadic_square (c : Leaf) :
    ∃ i j : ℕ, i < 2 ^ level c ∧ j < 2 ^ level c ∧
      (square c).side = 4 / (2 : ℝ) ^ level c ∧
      (square c).left = i * (square c).side ∧ (square c).bottom = j * (square c).side := by
  cases c with
  | inl c =>
    refine ⟨c.val.1.val, c.val.2.val, c.val.1.isLt, c.val.2.isLt, ?_, ?_, ?_⟩ <;>
      norm_num [square, level, oldSquare]
  | inr c =>
    refine ⟨2 + c.1.val, 2 + c.2.val, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [level]
      have := c.1.isLt
      omega
    · norm_num [level]
      have := c.2.isLt
      omega
    · norm_num [square, level, childSquare]
    · push_cast
      simp only [square, childSquare]
      ring
    · push_cast
      simp only [square, childSquare]
      ring

/-- All leaf sizes are one or one-half, hence the 2:1 bound holds on every edge. -/
theorem two_to_one (a b : Leaf) : (square a).side ≤ 2 * (square b).side := by
  cases a <;> cases b <;> norm_num [square, oldSquare, childSquare]

theorem patch_interior : (oldSquare parent).closed ⊆ root.interior := by
  intro z hz
  norm_num [Square.closed, oldSquare, parent, Square.right, Square.top] at hz
  norm_num [Square.interior, root, Square.right, Square.top]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

def west : Leaf := .inl ⟨(0, 1), by decide⟩

/-- The west coarse edge meets two distinct half-edges of children. -/
theorem west_hanging :
    let a := square west
    let b := square (.inr (0, 0))
    let c := square (.inr (0, 1))
    a.verticalFace b ∧ a.verticalFace c ∧
      max a.bottom b.bottom = 1 ∧ min a.top b.top = 3 / 2 ∧
      max a.bottom c.bottom = 3 / 2 ∧ min a.top c.top = 2 := by
  norm_num [west, square, oldSquare, childSquare, Square.verticalFace, Square.right, Square.top]

end

end Navier.HangingFaceFlux.FrozenTrace
