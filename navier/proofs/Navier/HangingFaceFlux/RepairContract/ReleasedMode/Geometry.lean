import Navier.HangingFaceFlux.FrozenTrace.Geometry

/-! The alternate RT₀ control splits the east neighbor before the marked parent. -/

open Set
open scoped Function

namespace Navier.HangingFaceFlux.RepairContract.ReleasedMode.Alternate

open FrozenTrace (Square OldLeaf Child root parent oldSquare oldGrid)

def east : OldLeaf := (2, 1)

def split (marked : Bool) (c : OldLeaf) : Bool :=
  decide (c = east ∨ (marked = true ∧ c = parent))

abbrev Kept (marked : Bool) := {c : OldLeaf // split marked c = false}
abbrev Divided (marked : Bool) := {c : OldLeaf // split marked c = true}
abbrev Leaf (marked : Bool) := Kept marked ⊕ (Divided marked × Child)

theorem leaf_counts :
    Fintype.card (Kept true) = 14 ∧ Fintype.card (Leaf false) = 19 ∧
      Fintype.card (Leaf true) = 22 := by decide +kernel

noncomputable section

def owner {marked : Bool} : Leaf marked → OldLeaf
  | .inl c => c
  | .inr (c, _) => c

def quarter (c : OldLeaf) (d : Child) : Square :=
  ⟨(c.1.val : ℝ) + (d.1.val : ℝ)/2, (c.2.val : ℝ) + (d.2.val : ℝ)/2, 1/2, by norm_num⟩

def layout {marked : Bool} : Leaf marked → Square
  | .inl c => oldSquare c
  | .inr (c, d) => quarter c d

private def quarterGrid (c : OldLeaf) : RectGrid 1 1 where
  x i := (c.1.val : ℝ) + (i.val : ℝ)/2
  y i := (c.2.val : ℝ) + (i.val : ℝ)/2
  x_strict _ _ h := by linarith [(Nat.cast_lt (α := ℝ)).mpr h]
  y_strict _ _ h := by linarith [(Nat.cast_lt (α := ℝ)).mpr h]

private theorem old_cell (c : OldLeaf) : (oldSquare c).cell = oldGrid.cell c := by
  simp [Square.cell, Square.right, Square.top, oldSquare, oldGrid, RectGrid.cell,
    RectGrid.xLower, RectGrid.xUpper, RectGrid.yLower, RectGrid.yUpper]

theorem unit_disjoint {a b : OldLeaf} (h : a ≠ b) :
    Disjoint (oldSquare a).cell (oldSquare b).cell := by
  simp only [old_cell]
  exact oldGrid.disjoint_cells h

private theorem quarter_cell (c : OldLeaf) (d : Child) : (quarter c d).cell = (quarterGrid c).cell d := by
  simp only [Square.cell, Square.right, Square.top, quarter, quarterGrid, RectGrid.cell,
    RectGrid.xLower, RectGrid.xUpper, RectGrid.yLower, RectGrid.yUpper, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem quarter_partition (c : OldLeaf) : (⋃ d, (quarter c d).cell) = (oldSquare c).cell := by
  simp only [quarter_cell, (quarterGrid c).iUnion_cell_eq]
  norm_num [quarterGrid, oldSquare, Square.cell, Square.right, Square.top]

theorem cell_subset_owner {marked : Bool} (c : Leaf marked) :
    (layout c).cell ⊆ (oldSquare (owner c)).cell := by
  cases c with
  | inl c => exact Subset.rfl
  | inr c =>
    rw [layout, owner, ← quarter_partition]
    exact subset_iUnion (fun d : Child => (quarter c.1 d).cell) c.2

theorem partition (marked : Bool) : (⋃ c : Leaf marked, (layout c).cell) = root.cell := by
  ext z
  rw [← FrozenTrace.old_partition]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c, hz⟩
    exact ⟨owner c, cell_subset_owner c hz⟩
  · rintro ⟨c, hz⟩
    cases h : split marked c with
    | false => exact ⟨.inl ⟨c,h⟩,hz⟩
    | true =>
      rw [← quarter_partition] at hz
      obtain ⟨d,hd⟩ := mem_iUnion.mp hz
      exact ⟨.inr (⟨c,h⟩,d),hd⟩

theorem disjoint_cells (marked : Bool) : Pairwise (Disjoint on fun c : Leaf marked => (layout c).cell) := by
  intro a b hab
  by_cases h : owner a = owner b
  · cases a with
    | inl a =>
      cases b with
      | inl b => exact (hab (congrArg Sum.inl (Subtype.ext h))).elim
      | inr b =>
        have he : a.val = b.1.val := h
        exact (Bool.false_ne_true (a.property.symm.trans ((congrArg (split marked) he).trans b.1.property))).elim
    | inr a =>
      cases b with
      | inl b =>
        have he : b.val = a.1.val := h.symm
        exact (Bool.false_ne_true (b.property.symm.trans ((congrArg (split marked) he).trans a.1.property))).elim
      | inr b =>
        obtain ⟨a,i⟩ := a
        obtain ⟨b,j⟩ := b
        have hab' : a = b := Subtype.ext h
        subst b
        simp only [Function.onFun, layout, quarter_cell]
        exact (quarterGrid a).disjoint_cells (fun eq => hab (by rw [eq]))
  · exact (unit_disjoint h).mono (cell_subset_owner a) (cell_subset_owner b)

theorem balanced {marked : Bool} (a b : Leaf marked) : (layout a).side ≤ 2*(layout b).side := by
  cases a <;> cases b <;> norm_num [layout, quarter, oldSquare]

/-- Coordinates on the half-unit lattice for the exact atomic adjacency checks. -/
def x2 {marked : Bool} : Leaf marked → ℕ
  | .inl c => 2*c.val.1.val
  | .inr (c,d) => 2*c.val.1.val+d.1.val

def y2 {marked : Bool} : Leaf marked → ℕ
  | .inl c => 2*c.val.2.val
  | .inr (c,d) => 2*c.val.2.val+d.2.val

def span {marked : Bool} : Leaf marked → ℕ
  | .inl _ => 2
  | .inr _ => 1

def VAdj {marked : Bool} (a b : Leaf marked) : Prop :=
  x2 a + span a = x2 b ∧ y2 a < y2 b + span b ∧ y2 b < y2 a + span a

def HAdj {marked : Bool} (a b : Leaf marked) : Prop :=
  y2 a + span a = y2 b ∧ x2 a < x2 b + span b ∧ x2 b < x2 a + span a

instance {marked : Bool} (a b : Leaf marked) : Decidable (VAdj a b) := by unfold VAdj; infer_instance
instance {marked : Bool} (a b : Leaf marked) : Decidable (HAdj a b) := by unfold HAdj; infer_instance

private theorem coordinates {marked : Bool} (c : Leaf marked) :
    (layout c).left = (x2 c : ℝ)/2 ∧ (layout c).bottom = (y2 c : ℝ)/2 ∧
      (layout c).right = ((x2 c : ℝ)+span c)/2 ∧
      (layout c).top = ((y2 c : ℝ)+span c)/2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> cases c <;>
    simp [layout, oldSquare, quarter, x2, y2, span, Square.right, Square.top] <;> ring

theorem vAdj_of_face {marked : Bool} {a b : Leaf marked}
    (h : (layout a).verticalFace (layout b)) : VAdj a b := by
  obtain ⟨ax,ay,ar,at'⟩ := coordinates a
  obtain ⟨bx,by',br,bt⟩ := coordinates b
  have p := h.1
  have q := (le_max_left _ _).trans_lt (h.2.trans_le (min_le_right _ _))
  have r := (le_max_right _ _).trans_lt (h.2.trans_le (min_le_left _ _))
  rw [ar,bx] at p
  rw [ay,bt] at q
  rw [by',at'] at r
  exact ⟨by exact_mod_cast (by linarith : (x2 a : ℝ)+span a = x2 b),
    by exact_mod_cast (by linarith : (y2 a : ℝ) < (y2 b : ℝ)+span b),
    by exact_mod_cast (by linarith : (y2 b : ℝ) < (y2 a : ℝ)+span a)⟩

theorem hAdj_of_face {marked : Bool} {a b : Leaf marked}
    (h : (layout a).horizontalFace (layout b)) : HAdj a b := by
  obtain ⟨ax,ay,ar,at'⟩ := coordinates a
  obtain ⟨bx,by',br,bt⟩ := coordinates b
  have p := h.1
  have q := (le_max_left _ _).trans_lt (h.2.trans_le (min_le_right _ _))
  have r := (le_max_right _ _).trans_lt (h.2.trans_le (min_le_left _ _))
  rw [at',by'] at p
  rw [ax,br] at q
  rw [bx,ar] at r
  exact ⟨by exact_mod_cast (by linarith : (y2 a : ℝ)+span a = y2 b),
    by exact_mod_cast (by linarith : (x2 a : ℝ) < (x2 b : ℝ)+span b),
    by exact_mod_cast (by linarith : (x2 b : ℝ) < (x2 a : ℝ)+span a)⟩

end
end Navier.HangingFaceFlux.RepairContract.ReleasedMode.Alternate
