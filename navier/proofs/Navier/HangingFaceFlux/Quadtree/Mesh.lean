import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! Dyadic cells, leaf lists, edge adjacency and 2:1 balance on the unit square.
At resolution `D` a cell of level `l ≤ D` has integral width `2 ^ (D - l)`. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)

/-- The square `[i, i + 1] × [j, j + 1]` scaled by `2 ^ (-l)`. -/
@[ext] structure Cell where
  l : ℕ
  i : ℕ
  j : ℕ
  deriving DecidableEq, Repr

/-- The side met on the other cell of an edge. -/
def opposite : Side → Side
  | .west => .east | .east => .west | .south => .north | .north => .south

@[simp] theorem opposite_opposite (s : Side) : opposite (opposite s) = s := by cases s <;> rfl

namespace Cell

def child (c : Cell) (a b : Fin 2) : Cell := ⟨c.l + 1, 2 * c.i + a, 2 * c.j + b⟩

/-- Lower left, lower right, upper right, upper left, as in `Rt0Patch`. -/
def children (c : Cell) : List Cell := [c.child 0 0, c.child 1 0, c.child 1 1, c.child 0 1]

theorem mem_children {c d : Cell} : d ∈ c.children ↔ ∃ a b, d = c.child a b := by
  constructor
  · intro h
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> exact ⟨_, _, h⟩
  · rintro ⟨a, b, rfl⟩
    fin_cases a <;> fin_cases b <;> simp [children]

theorem child_injective {c c' : Cell} {a b a' b' : Fin 2} (h : c.child a b = c'.child a' b') :
    c = c' ∧ a = a' ∧ b = b' := by
  simp only [child, Cell.mk.injEq] at h
  obtain ⟨hl, hi, hj⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  have ha' := a'.isLt
  have hb' := b'.isLt
  refine ⟨Cell.ext (by omega) (by omega) (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Integral width at resolution `D`. -/
def w (D : ℕ) (c : Cell) : ℕ := 2 ^ (D - c.l)
def x0 (D : ℕ) (c : Cell) : ℕ := c.i * c.w D
def y0 (D : ℕ) (c : Cell) : ℕ := c.j * c.w D

theorem w_pos (D : ℕ) (c : Cell) : 0 < c.w D := Nat.two_pow_pos _

/-- Width of every child. -/
theorem child_w (D : ℕ) (c : Cell) (a b : Fin 2) : (c.child a b).w D = 2 ^ (D - (c.l + 1)) := rfl

theorem w_split {D : ℕ} {c : Cell} (h : c.l < D) : c.w D = 2 * 2 ^ (D - (c.l + 1)) := by
  unfold w
  rw [← pow_succ']
  congr 1
  omega

theorem child_x0 {D : ℕ} {c : Cell} (h : c.l < D) (a b : Fin 2) :
    (c.child a b).x0 D = c.x0 D + a * 2 ^ (D - (c.l + 1)) := by
  unfold x0
  rw [w_split h, child_w]
  simp only [child]
  ring

theorem child_y0 {D : ℕ} {c : Cell} (h : c.l < D) (a b : Fin 2) :
    (c.child a b).y0 D = c.y0 D + b * 2 ^ (D - (c.l + 1)) := by
  unfold y0
  rw [w_split h, child_w]
  simp only [child]
  ring

theorem fin_two_val (a : Fin 2) : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega

/-- `K`'s side `s` meets the opposite side of `M` in a segment of positive length. -/
def SideAdj (D : ℕ) (K : Cell) (s : Side) (M : Cell) : Prop :=
  match s with
  | .east => K.x0 D + K.w D = M.x0 D ∧ K.y0 D < M.y0 D + M.w D ∧ M.y0 D < K.y0 D + K.w D
  | .west => M.x0 D + M.w D = K.x0 D ∧ K.y0 D < M.y0 D + M.w D ∧ M.y0 D < K.y0 D + K.w D
  | .north => K.y0 D + K.w D = M.y0 D ∧ K.x0 D < M.x0 D + M.w D ∧ M.x0 D < K.x0 D + K.w D
  | .south => M.y0 D + M.w D = K.y0 D ∧ K.x0 D < M.x0 D + M.w D ∧ M.x0 D < K.x0 D + K.w D

instance (D : ℕ) (K : Cell) (s : Side) (M : Cell) : Decidable (SideAdj D K s M) := by
  cases s <;> unfold SideAdj <;> infer_instance

def Adj (D : ℕ) (K M : Cell) : Prop :=
  SideAdj D K .west M ∨ SideAdj D K .east M ∨ SideAdj D K .south M ∨ SideAdj D K .north M

instance (D : ℕ) (K M : Cell) : Decidable (Adj D K M) := by unfold Adj; infer_instance

/-- Interiors meet. -/
def Overlap (D : ℕ) (K M : Cell) : Prop :=
  K.x0 D < M.x0 D + M.w D ∧ M.x0 D < K.x0 D + K.w D ∧
    K.y0 D < M.y0 D + M.w D ∧ M.y0 D < K.y0 D + K.w D

instance (D : ℕ) (K M : Cell) : Decidable (Overlap D K M) := by unfold Overlap; infer_instance

theorem sideAdj_opposite {D : ℕ} {K M : Cell} {s : Side} :
    SideAdj D K s M ↔ SideAdj D M (opposite s) K := by
  cases s <;> simp only [SideAdj, opposite] <;> omega

theorem adj_symm {D : ℕ} {K M : Cell} : Adj D K M ↔ Adj D M K := by
  unfold Adj SideAdj
  omega

theorem not_adj_self (D : ℕ) (K : Cell) : ¬ Adj D K K := by
  have := K.w_pos D
  unfold Adj SideAdj
  omega

/-- A side met by a cell is met by one of the two children along it. -/
theorem exists_child_adj {D : ℕ} {K M : Cell} (hK : K.l < D) (h : Adj D K M) :
    ∃ a b, Adj D (K.child a b) M := by
  have hw := w_split hK
  have hM := M.w_pos D
  have hq : 0 < 2 ^ (D - (K.l + 1)) := Nat.two_pow_pos _
  unfold Adj SideAdj at h
  simp only [Adj, SideAdj, child_x0 hK, child_y0 hK, child_w]
  generalize 2 ^ (D - (K.l + 1)) = q at *
  rcases h with h | h | h | h
  · by_cases hy : M.y0 D < K.y0 D + q
    · exact ⟨0, 0, Or.inl (by simp only [Fin.val_zero]; omega)⟩
    · exact ⟨0, 1, Or.inl (by simp only [Fin.val_zero, Fin.val_one]; omega)⟩
  · by_cases hy : M.y0 D < K.y0 D + q
    · exact ⟨1, 0, Or.inr (Or.inl (by simp only [Fin.val_zero, Fin.val_one]; omega))⟩
    · exact ⟨1, 1, Or.inr (Or.inl (by simp only [Fin.val_one]; omega))⟩
  · by_cases hx : M.x0 D < K.x0 D + q
    · exact ⟨0, 0, Or.inr (Or.inr (Or.inl (by simp only [Fin.val_zero]; omega)))⟩
    · exact ⟨1, 0, Or.inr (Or.inr (Or.inl (by simp only [Fin.val_zero, Fin.val_one]; omega)))⟩
  · by_cases hx : M.x0 D < K.x0 D + q
    · exact ⟨0, 1, Or.inr (Or.inr (Or.inr (by simp only [Fin.val_zero, Fin.val_one]; omega)))⟩
    · exact ⟨1, 1, Or.inr (Or.inr (Or.inr (by simp only [Fin.val_one]; omega)))⟩

/-- A cell outside `K` meeting a child of `K` meets `K`. -/
theorem adj_of_child_adj {D : ℕ} {K M : Cell} (hK : K.l < D) {a b : Fin 2}
    (h : Adj D (K.child a b) M) (hno : ¬ Overlap D K M) : Adj D K M := by
  have hw := w_split hK
  have hM := M.w_pos D
  have hq : 0 < 2 ^ (D - (K.l + 1)) := Nat.two_pow_pos _
  unfold Overlap at hno
  simp only [Adj, SideAdj, child_x0 hK, child_y0 hK, child_w] at h ⊢
  generalize 2 ^ (D - (K.l + 1)) = q at *
  rcases fin_two_val a with ha | ha <;> rcases fin_two_val b with hb | hb <;>
    simp only [ha, hb, zero_mul, one_mul, add_zero] at h <;> omega

theorem overlap_child {D : ℕ} {K : Cell} (hK : K.l < D) (a b : Fin 2) :
    Overlap D K (K.child a b) := by
  have hw := w_split hK
  have hq : 0 < 2 ^ (D - (K.l + 1)) := Nat.two_pow_pos _
  simp only [Overlap, child_x0 hK, child_y0 hK, child_w]
  generalize 2 ^ (D - (K.l + 1)) = q at *
  rcases fin_two_val a with ha | ha <;> rcases fin_two_val b with hb | hb <;>
    simp only [ha, hb, zero_mul, one_mul, add_zero] <;> omega

theorem overlap_symm {D : ℕ} {K M : Cell} : Overlap D K M ↔ Overlap D M K := by
  unfold Overlap; omega

/-- The interior of a grandchild meets the ancestor. -/
theorem overlap_grandchild {D : ℕ} {K : Cell} (hK : K.l + 1 < D) (a b a' b' : Fin 2) :
    Overlap D K ((K.child a b).child a' b') := by
  have hK' : (K.child a b).l < D := by simp only [child]; omega
  have hw := w_split (c := K) (by omega : K.l < D)
  have hw' := w_split hK'
  have hq : 0 < 2 ^ (D - ((K.child a b).l + 1)) := Nat.two_pow_pos _
  simp only [Overlap, child_x0 hK', child_y0 hK', child_w,
    child_x0 (c := K) (by omega : K.l < D), child_y0 (c := K) (by omega : K.l < D)]
  rw [child_w] at hw'
  generalize 2 ^ (D - ((K.child a b).l + 1)) = q at *
  generalize 2 ^ (D - (K.l + 1)) = p at *
  rcases fin_two_val a with ha | ha <;> rcases fin_two_val b with hb | hb <;>
    rcases fin_two_val a' with ha' | ha' <;> rcases fin_two_val b' with hb' | hb' <;>
    simp only [ha, hb, ha', hb', zero_mul, one_mul, add_zero] <;> omega

/-- The neighbouring square of the same level, inside the unit square. -/
def across (K : Cell) : Side → Option Cell
  | .east => if K.i + 1 < 2 ^ K.l ∧ K.j < 2 ^ K.l then some ⟨K.l, K.i + 1, K.j⟩ else none
  | .west => if 0 < K.i ∧ K.i < 2 ^ K.l ∧ K.j < 2 ^ K.l then some ⟨K.l, K.i - 1, K.j⟩ else none
  | .north => if K.j + 1 < 2 ^ K.l ∧ K.i < 2 ^ K.l then some ⟨K.l, K.i, K.j + 1⟩ else none
  | .south => if 0 < K.j ∧ K.j < 2 ^ K.l ∧ K.i < 2 ^ K.l then some ⟨K.l, K.i, K.j - 1⟩ else none

theorem across_spec {K B : Cell} {s : Side} (h : K.across s = some B) :
    B.l = K.l ∧ K.i < 2 ^ K.l ∧ K.j < 2 ^ K.l ∧ B.i < 2 ^ K.l ∧ B.j < 2 ^ K.l ∧
      match s with
      | .east => B.i = K.i + 1 ∧ B.j = K.j
      | .west => B.i + 1 = K.i ∧ B.j = K.j
      | .north => B.i = K.i ∧ B.j = K.j + 1
      | .south => B.i = K.i ∧ B.j + 1 = K.j := by
  cases s <;> simp only [across] at h <;> split_ifs at h with h1 <;>
    simp only [Option.some.injEq] at h <;> subst h <;> dsimp only <;> omega

theorem across_of_spec {K B : Cell} {s : Side} (hl : B.l = K.l) (hi : B.i < 2 ^ K.l)
    (hj : B.j < 2 ^ K.l) (hKi : K.i < 2 ^ K.l) (hKj : K.j < 2 ^ K.l)
    (hs : match s with
      | .east => B.i = K.i + 1 ∧ B.j = K.j
      | .west => B.i + 1 = K.i ∧ B.j = K.j
      | .north => B.i = K.i ∧ B.j = K.j + 1
      | .south => B.i = K.i ∧ B.j + 1 = K.j) : K.across s = some B := by
  cases s <;> dsimp only at hs <;> simp only [across] <;> rw [if_pos (by omega)] <;>
    simp only [Option.some.injEq] <;>
    exact Cell.ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

theorem across_opposite {K B : Cell} {s : Side} (h : K.across s = some B) :
    B.across (opposite s) = some K := by
  obtain ⟨hl, hKi, hKj, hi, hj, hs⟩ := across_spec h
  cases s <;> dsimp only at hs <;> exact across_of_spec hl.symm (by rw [hl]; omega)
    (by rw [hl]; omega) (by rw [hl]; omega) (by rw [hl]; omega) (by dsimp only [opposite]; omega)

theorem across_injective {K K' B : Cell} {s : Side} (h : K.across s = some B)
    (h' : K'.across s = some B) : K = K' := by
  obtain ⟨hl, -, -, -, -, hs⟩ := across_spec h
  obtain ⟨hl', -, -, -, -, hs'⟩ := across_spec h'
  cases s <;> dsimp only at hs hs' <;> exact Cell.ext (by omega) (by omega) (by omega)

/-- Across a side of a child lies a sibling or a child of the parent's neighbour. -/
theorem across_child {B B' : Cell} {s : Side} {a b : Fin 2}
    (h : (B.child a b).across s = some B') :
    (∃ a' b', B' = B.child a' b') ∨ ∃ K, B.across s = some K ∧ ∃ a' b', B' = K.child a' b' := by
  obtain ⟨hl, hKi, hKj, hi, hj, hs⟩ := across_spec h
  have hp : 2 ^ (B.l + 1) = 2 * 2 ^ B.l := by rw [pow_succ]; ring
  simp only [child] at hl hKi hKj hi hj hs
  rw [hp] at hKi hKj hi hj
  rcases fin_two_val a with ha | ha <;> rcases fin_two_val b with hb | hb <;>
    simp only [ha, hb, add_zero] at hKi hKj hs <;> cases s <;> dsimp only at hs
  all_goals first
    | exact Or.inl ⟨⟨B'.i % 2, by omega⟩, ⟨B'.j % 2, by omega⟩,
        Cell.ext (by simp only [child]; omega) (by simp only [child]; omega)
          (by simp only [child]; omega)⟩
    | exact Or.inr ⟨⟨B.l, B'.i / 2, B'.j / 2⟩,
        across_of_spec rfl (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega)
          (by dsimp only; omega),
        ⟨B'.i % 2, by omega⟩, ⟨B'.j % 2, by omega⟩,
        Cell.ext (by simp only [child]; omega) (by simp only [child]; omega)
          (by simp only [child]; omega)⟩

end Cell

open Cell

/-! ## Leaf lists -/

/-- Edge 2:1 balance. -/
def Balanced (D : ℕ) (L : List Cell) : Prop := ∀ K ∈ L, ∀ M ∈ L, Adj D K M → K.l ≤ M.l + 1

instance (D : ℕ) (L : List Cell) : Decidable (Balanced D L) := by unfold Balanced; infer_instance

/-- Distinct leaves have disjoint interiors. -/
def Separated (D : ℕ) (L : List Cell) : Prop := ∀ K ∈ L, ∀ M ∈ L, K ≠ M → ¬ Overlap D K M

instance (D : ℕ) (L : List Cell) : Decidable (Separated D L) := by
  unfold Separated; infer_instance

def Contains (D : ℕ) (c : Cell) (x y : ℕ) : Prop :=
  c.x0 D ≤ x ∧ x < c.x0 D + c.w D ∧ c.y0 D ≤ y ∧ y < c.y0 D + c.w D

instance (D : ℕ) (c : Cell) (x y : ℕ) : Decidable (Contains D c x y) := by
  unfold Contains; infer_instance

/-- Every unit point at resolution `D` lies in exactly one leaf of the unit square. -/
def Tiles (D : ℕ) (L : List Cell) : Prop :=
  (∀ c ∈ L, c.l ≤ D ∧ c.i < 2 ^ c.l ∧ c.j < 2 ^ c.l) ∧
    ∀ x < 2 ^ D, ∀ y < 2 ^ D, (L.filter fun c => decide (Contains D c x y)).length = 1

instance (D : ℕ) (L : List Cell) : Decidable (Tiles D L) := by unfold Tiles; infer_instance

end Navier.HangingFaceFlux.Quadtree
