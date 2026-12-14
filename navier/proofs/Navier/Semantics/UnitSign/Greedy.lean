import Navier.Semantics.UnitSign.Heredity
import Navier.Semantics.UnitSign.Completeness
import Mathlib.Data.Set.Card

/-! Greedy dyadic tilings are minimal (report 3.2, 5.1).

A cell is a `Leaf` with `index < 2^depth`. `Greedy.Rejected N p` is the set of cells that fail
the leaf test. By heredity it is closed under taking parents, and no leaf of an accepting
dyadic tiling contains a rejected cell. Each rejected cell `c` therefore has a leaf starting at
its midpoint; midpoints of distinct cells differ and are positive, so an accepting tiling has
at least one leaf per rejected cell plus the leaf at `0`. When the rejected cells are finite,
greedy bisection splits exactly them, attains this count, and is the coarsest accepting
dyadic tiling: every accepting dyadic tiling refines it.

Tree order is index arithmetic: `Below a l` says that `l` is `a` or a descendant of `a`. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace Greedy

/-- The cell `[0, 1]`. -/
def root : Leaf := ⟨0, 0⟩

def leftChild (c : Leaf) : Leaf := ⟨c.depth + 1, 2 * c.index⟩

def rightChild (c : Leaf) : Leaf := ⟨c.depth + 1, 2 * c.index + 1⟩

/-- `l` is `a` or a descendant of `a` in the dyadic tree. -/
def Below (a l : Leaf) : Prop := a.depth ≤ l.depth ∧ l.index / 2 ^ (l.depth - a.depth) = a.index

/-- Dyadic cells of `[0, 1]` that fail the leaf test. -/
def Rejected (N : ℕ) (p : ℝ[X]) : Set Leaf :=
  {c | c.index < 2 ^ c.depth ∧ ¬ LeafPositive N p c}

theorem leaf_eq {a c : Leaf} (h1 : a.depth = c.depth) (h2 : a.index = c.index) : a = c := by
  cases a
  cases c
  simp_all

/-! Grid arithmetic: compare ends of cells at a common depth. -/

theorem low_mul (c : Leaf) {e : ℕ} (h : c.depth ≤ e) :
    c.low * 2 ^ e = ((c.index * 2 ^ (e - c.depth) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Leaf.low, pow_add]
  push_cast
  field_simp

theorem high_mul (c : Leaf) {e : ℕ} (h : c.depth ≤ e) :
    c.high * 2 ^ e = (((c.index + 1) * 2 ^ (e - c.depth) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Leaf.high_eq, pow_add]
  push_cast
  field_simp

theorem grid_lt {x y : ℝ} {e m n : ℕ} (hx : x * 2 ^ e = m) (hy : y * 2 ^ e = n) :
    x < y ↔ m < n := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  rw [← mul_lt_mul_iff_of_pos_right hp, hx, hy, Nat.cast_lt]

theorem grid_le {x y : ℝ} {e m n : ℕ} (hx : x * 2 ^ e = m) (hy : y * 2 ^ e = n) :
    x ≤ y ↔ m ≤ n := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  rw [← mul_le_mul_iff_of_pos_right hp, hx, hy, Nat.cast_le]

theorem grid_eq {x y : ℝ} {e m n : ℕ} (hx : x * 2 ^ e = m) (hy : y * 2 ^ e = n) :
    x = y ↔ m = n := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  rw [← mul_left_inj' hp.ne', hx, hy, Nat.cast_inj]

theorem low_self (c : Leaf) : c.low * 2 ^ c.depth = (c.index : ℕ) := by
  simpa using low_mul c le_rfl

theorem high_self (c : Leaf) : c.high * 2 ^ c.depth = (c.index + 1 : ℕ) := by
  simpa using high_mul c le_rfl

theorem root_low : root.low = 0 := by simp [root, Leaf.low]

theorem root_high : root.high = 1 := by simp [root, Leaf.high, Leaf.low, Leaf.width]

theorem leftChild_low (c : Leaf) : (leftChild c).low = c.low := by
  rw [grid_eq (low_self (leftChild c)) (low_mul c (by simp [leftChild] : c.depth ≤ _))]
  simp [leftChild]
  ring

theorem leftChild_high (c : Leaf) : (leftChild c).high = (rightChild c).low := by
  rw [grid_eq (high_self (leftChild c)) (low_self (rightChild c))]
  simp [leftChild, rightChild]

theorem rightChild_high (c : Leaf) : (rightChild c).high = c.high := by
  rw [grid_eq (high_self (rightChild c)) (high_mul c (by simp [rightChild] : c.depth ≤ _))]
  simp [rightChild]
  ring

/-! Tree order. -/

theorem Below.refl (a : Leaf) : Below a a := ⟨le_rfl, by simp⟩

theorem Below.trans {a b l : Leaf} (hab : Below a b) (hbl : Below b l) : Below a l := by
  refine ⟨hab.1.trans hbl.1, ?_⟩
  rw [show l.depth - a.depth = (l.depth - b.depth) + (b.depth - a.depth) by
    have := hab.1; have := hbl.1; omega, pow_add, ← Nat.div_div_eq_div_mul, hbl.2, hab.2]

theorem Below.chain {a b l : Leaf} (ha : Below a l) (hb : Below b l) (h : a.depth ≤ b.depth) :
    Below a b := by
  refine ⟨h, ?_⟩
  rw [← hb.2, Nat.div_div_eq_div_mul, ← pow_add, show l.depth - b.depth + (b.depth - a.depth) =
    l.depth - a.depth by have := hb.1; omega, ha.2]

theorem Below.eq_of_depth {a l : Leaf} (h : Below a l) (hd : a.depth = l.depth) : a = l := by
  have := h.2
  rw [hd, Nat.sub_self, pow_zero, Nat.div_one] at this
  exact leaf_eq hd this.symm

theorem Below.antisymm {a l : Leaf} (h : Below a l) (h' : Below l a) : a = l :=
  h.eq_of_depth (le_antisymm h.1 h'.1)

theorem below_leftChild (c : Leaf) : Below c (leftChild c) :=
  ⟨by simp [leftChild], by simp [leftChild]⟩

theorem below_rightChild (c : Leaf) : Below c (rightChild c) :=
  ⟨by simp [rightChild], by simp [rightChild]; omega⟩

theorem Below.depth_lt {a l : Leaf} (h : Below a l) (hne : a ≠ l) : a.depth < l.depth :=
  lt_of_le_of_ne h.1 fun hd => hne (h.eq_of_depth hd)

theorem Below.valid {a l : Leaf} (h : Below a l) (hl : l.index < 2 ^ l.depth) :
    a.index < 2 ^ a.depth := by
  rw [← h.2, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
    show a.depth + (l.depth - a.depth) = l.depth by have := h.1; omega]
  exact hl

theorem below_root_iff {l : Leaf} : Below root l ↔ l.index < 2 ^ l.depth := by
  simp only [Below, root, zero_le, Nat.sub_zero, true_and]
  exact Nat.div_eq_zero_iff_lt (by positivity)

/-- `l` lies inside `a` as an interval. -/
theorem Below.within {a l : Leaf} (h : Below a l) : a.low ≤ l.low ∧ l.high ≤ a.high := by
  obtain ⟨hd, hi⟩ := h
  have hk : 0 < 2 ^ (l.depth - a.depth) := by positivity
  have h1 : a.index * 2 ^ (l.depth - a.depth) ≤ l.index := hi ▸ Nat.div_mul_le_self _ _
  have h2 : l.index < (a.index + 1) * 2 ^ (l.depth - a.depth) :=
    (Nat.div_lt_iff_lt_mul hk).mp (hi ▸ Nat.lt_succ_self _)
  constructor
  · rw [grid_le (low_mul a hd) (low_self l)]
    exact h1
  · rw [grid_le (high_self l) (high_mul a hd)]
    omega

theorem nat_mid {a i P : ℕ} (h1 : a * (2 * P) < 2 * i + 1) (h2 : 2 * i + 1 < (a + 1) * (2 * P)) :
    i / P = a := by
  rw [show a * (2 * P) = 2 * (a * P) by ring] at h1
  rw [show (a + 1) * (2 * P) = 2 * (a * P) + 2 * P by ring] at h2
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [show (a + 1) * P = a * P + P by ring]
    omega

/-- A cell holding the midpoint of `c` in its interior contains `c`. -/
theorem below_of_mid_mem {c l : Leaf} (h : (rightChild c).low ∈ Set.Ioo l.low l.high) :
    Below l c := by
  rcases le_or_gt l.depth c.depth with hle | hlt
  · have hl : l.depth ≤ c.depth + 1 := by omega
    have h1 := (grid_lt (low_mul l hl) (low_self (rightChild c))).mp h.1
    have h2 := (grid_lt (low_self (rightChild c)) (high_mul l hl)).mp h.2
    simp only [rightChild] at h1 h2
    rw [show c.depth + 1 - l.depth = (c.depth - l.depth) + 1 by omega, pow_succ,
      mul_comm (2 ^ (c.depth - l.depth)) 2] at h1 h2
    exact ⟨hle, nat_mid h1 h2⟩
  · exfalso
    have hc : (rightChild c).depth ≤ l.depth := by simp [rightChild]; omega
    have h1 := (grid_lt (low_self l) (low_mul (rightChild c) hc)).mp h.1
    have h2 := (grid_lt (low_mul (rightChild c) hc) (high_self l)).mp h.2
    omega

/-- A cell starting at the midpoint of `c` is a strict descendant of `c`. -/
theorem below_of_low_eq_mid {c l : Leaf} (h : l.low = (rightChild c).low) :
    Below c l ∧ c.depth < l.depth := by
  rcases le_or_gt l.depth c.depth with hle | hlt
  · exfalso
    have hl : l.depth ≤ c.depth + 1 := by omega
    have h1 := (grid_eq (low_mul l hl) (low_self (rightChild c))).mp h
    simp only [rightChild] at h1
    rw [show c.depth + 1 - l.depth = (c.depth - l.depth) + 1 by omega, pow_succ,
      show l.index * (2 ^ (c.depth - l.depth) * 2) = 2 * (l.index * 2 ^ (c.depth - l.depth)) by
        ring] at h1
    omega
  · have hc : (rightChild c).depth ≤ l.depth := by simp [rightChild]; omega
    have h1 := (grid_eq (low_self l) (low_mul (rightChild c) hc)).mp h
    simp only [rightChild] at h1
    refine ⟨⟨hlt.le, ?_⟩, hlt⟩
    rw [h1, show l.depth - c.depth = (l.depth - (c.depth + 1)) + 1 by omega, pow_succ,
      mul_comm (2 * c.index + 1), Nat.mul_div_mul_left _ _ (by positivity)]
    omega

/-- A cell starting where a coarser cell starts lies inside it. -/
theorem below_of_low_eq {a l : Leaf} (h : l.low = a.low) (hd : a.depth ≤ l.depth) :
    Below a l := by
  have h1 := (grid_eq (low_self l) (low_mul a hd)).mp h
  refine ⟨hd, ?_⟩
  rw [h1, Nat.mul_div_cancel _ (by positivity)]

theorem rightChild_low_inj {c c' : Leaf} (h : (rightChild c).low = (rightChild c').low) :
    c = c' := by
  obtain ⟨h1, h2⟩ := below_of_low_eq_mid h.symm
  obtain ⟨h3, h4⟩ := below_of_low_eq_mid h
  simp only [rightChild] at h2 h4
  have hd : c.depth = c'.depth := by omega
  have := h3.2
  simp only [rightChild, hd, Nat.add_sub_cancel_left, pow_one] at this
  exact leaf_eq hd (by omega)

theorem rightChild_low_mem {c : Leaf} (hc : c.index < 2 ^ c.depth) :
    (rightChild c).low ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨by unfold Leaf.low; positivity, ?_⟩
  rw [grid_lt (low_self (rightChild c)) (by simp : (1 : ℝ) * 2 ^ (c.depth + 1) =
    ((2 ^ (c.depth + 1) : ℕ) : ℝ))]
  simp only [rightChild, pow_succ]
  omega

/-! Facts about contiguous leaf lists. -/

theorem contiguous_le {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    start ≤ stop := by
  induction L generalizing start with
  | nil => exact le_of_eq h
  | cons l rest ih =>
    have := ih h.2
    have hw := l.width_pos
    rw [← h.1]
    unfold Leaf.high at this
    linarith

theorem contiguous_bounds {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    ∀ l ∈ L, start ≤ l.low ∧ l.high ≤ stop := by
  induction L generalizing start with
  | nil => simp
  | cons l rest ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h.1.ge, contiguous_le h.2⟩
    · have := ih h.2 m hm
      have hw := l.width_pos
      refine ⟨?_, this.2⟩
      rw [← h.1]
      unfold Leaf.high at this
      linarith

theorem contiguous_sorted {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    (L.map Leaf.low).Pairwise (· < ·) := by
  induction L generalizing start with
  | nil => simp
  | cons l rest ih =>
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih h.2⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have := (contiguous_bounds h.2 m hm).1
    have hw := l.width_pos
    unfold Leaf.high at this
    linarith

theorem contiguous_low_inj {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    Set.InjOn Leaf.low {l | l ∈ L} := fun _ hx _ hy hxy =>
  List.inj_on_of_nodup_map ((contiguous_sorted h).imp ne_of_lt) hx hy hxy

theorem contiguous_nodup {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop) :
    L.Nodup :=
  List.Nodup.of_map _ ((contiguous_sorted h).imp ne_of_lt)

/-- Half-open covering: every point of `[start, stop)` lies in some `[low, high)`. -/
theorem contiguous_cover {start stop : ℝ} {L : List Leaf} (h : Contiguous start L stop)
    {u : ℝ} (hu : u ∈ Set.Ico start stop) : ∃ l ∈ L, l.low ≤ u ∧ u < l.high := by
  induction L generalizing start with
  | nil =>
    have : start = stop := h
    exact absurd hu.2 (by rw [← this]; exact not_lt.mpr hu.1)
  | cons l rest ih =>
    by_cases hl : u < l.high
    · exact ⟨l, List.mem_cons_self .., h.1 ▸ hu.1, hl⟩
    · obtain ⟨m, hm, hmu⟩ := ih h.2 ⟨not_lt.mp hl, hu.2⟩
      exact ⟨m, List.mem_cons_of_mem _ hm, hmu⟩

theorem tiling_valid {L : List Leaf} (h : DyadicTiling L) : ∀ l ∈ L, l.index < 2 ^ l.depth := by
  intro l hl
  have := (contiguous_bounds h l hl).2
  rw [grid_le (high_self l)
    (by simp : (1 : ℝ) * 2 ^ l.depth = ((2 ^ l.depth : ℕ) : ℝ))] at this
  omega

/-- The first leaf of a dyadic tiling starts at `0`, every other leaf after `0`. -/
theorem tiling_head {L : List Leaf} (h : DyadicTiling L) :
    ∃ l₀ rest, L = l₀ :: rest ∧ l₀.low = 0 ∧ ∀ l ∈ rest, 0 < l.low := by
  cases L with
  | nil => exact absurd (h : (0 : ℝ) = 1) zero_ne_one
  | cons l₀ rest =>
    refine ⟨l₀, rest, rfl, h.1, fun l hl => ?_⟩
    have := (contiguous_bounds h.2 l hl).1
    have hw := l₀.width_pos
    have h0 : l₀.low = 0 := h.1
    unfold Leaf.high at this
    linarith

theorem ncard_mem_list {L : List Leaf} (h : L.Nodup) : {l | l ∈ L}.ncard = L.length := by
  rw [show {l | l ∈ L} = (L.toFinset : Set Leaf) by ext; simp, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h]

/-! Rejected cells. -/

theorem rejected_of_below {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {a c : Leaf}
    (hc : c ∈ Rejected N p) (h : Below a c) : a ∈ Rejected N p :=
  ⟨h.valid hc.1, fun ha => hc.2 (leafPositive_sub hN ha h.within.1 h.within.2)⟩

/-- Each rejected cell has a leaf of an accepting tiling starting at its midpoint. -/
theorem exists_leaf_mid {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hacc : ∀ l ∈ leaves, LeafPositive N p l) {c : Leaf}
    (hc : c ∈ Rejected N p) : ∃ l ∈ leaves, l.low = (rightChild c).low := by
  obtain ⟨l, hl, hlow, hhigh⟩ := contiguous_cover ht (rightChild_low_mem hc.1)
  refine ⟨l, hl, ?_⟩
  by_contra hne
  have hb := below_of_mid_mem ⟨lt_of_le_of_ne hlow hne, hhigh⟩
  exact hc.2 (leafPositive_sub hN (hacc l hl) hb.within.1 hb.within.2)

theorem depth_lt_ncard {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hfin : (Rejected N p).Finite) {c : Leaf} (hc : c ∈ Rejected N p) :
    c.depth < (Rejected N p).ncard := by
  let f : ℕ → Leaf := fun j => ⟨j, c.index / 2 ^ (c.depth - j)⟩
  have hsub : (Finset.range (c.depth + 1)).image f ⊆ hfin.toFinset := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Set.Finite.mem_toFinset]
    have := Finset.mem_range.mp hj
    exact rejected_of_below hN hc ⟨by simp [f]; omega, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun j j' h => congrArg Leaf.depth h),
    Finset.card_range, ← Set.ncard_eq_toFinset_card _ hfin] at hcard
  omega

/-! Greedy bisection. -/

open Classical in
/-- Bisection below `c` with fuel `n`: a visited cell of `S` is split while fuel remains; a
cell reached with no fuel left is kept as a leaf, in `S` or not. -/
def build (S : Set Leaf) : ℕ → Leaf → List Leaf
  | 0, c => [c]
  | n + 1, c => if c ∈ S then build S n (leftChild c) ++ build S n (rightChild c) else [c]

theorem mem_build_succ {S : Set Leaf} {n : ℕ} {c l : Leaf} :
    l ∈ build S (n + 1) c ↔
      (c ∈ S ∧ (l ∈ build S n (leftChild c) ∨ l ∈ build S n (rightChild c))) ∨
        (c ∉ S ∧ l = c) := by
  simp only [build]
  split_ifs with h <;> simp [h]

theorem build_contiguous (S : Set Leaf) (n : ℕ) (c : Leaf) :
    Contiguous c.low (build S n c) c.high := by
  induction n generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [build]
    split_ifs
    · have h1 := ih (leftChild c)
      have h2 := ih (rightChild c)
      rw [leftChild_low, leftChild_high] at h1
      rw [rightChild_high] at h2
      exact h1.append h2
    · exact ⟨rfl, rfl⟩

theorem build_below {S : Set Leaf} {n : ℕ} {c l : Leaf} (h : l ∈ build S n c) : Below c l := by
  induction n generalizing c with
  | zero =>
    simp only [build, List.mem_singleton] at h
    exact h ▸ Below.refl c
  | succ n ih =>
    rcases mem_build_succ.mp h with ⟨_, h | h⟩ | ⟨_, rfl⟩
    · exact (below_leftChild c).trans (ih h)
    · exact (below_rightChild c).trans (ih h)
    · exact Below.refl l

theorem build_stop {S : Set Leaf} {n : ℕ} {c l : Leaf} (h : l ∈ build S n c) :
    l ∉ S ∨ l.depth = c.depth + n := by
  induction n generalizing c with
  | zero =>
    simp only [build, List.mem_singleton] at h
    exact Or.inr (by simp [h])
  | succ n ih =>
    rcases mem_build_succ.mp h with ⟨_, h | h⟩ | ⟨hc, rfl⟩
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [leftChild] at h; omega)
    · rcases ih h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [rightChild] at h; omega)
    · exact Or.inl hc

/-- Every strict ancestor of a built leaf, at or below `c`, was split. -/
theorem build_ancestors {S : Set Leaf} {n : ℕ} {c l : Leaf} (h : l ∈ build S n c) :
    ∀ a, Below c a → Below a l → a ≠ l → a ∈ S := by
  induction n generalizing c with
  | zero =>
    simp only [build, List.mem_singleton] at h
    subst h
    intro a hca hal hne
    exact absurd (hal.antisymm hca) hne
  | succ n ih =>
    intro a hca hal hne
    rcases mem_build_succ.mp h with ⟨hc, h' | h'⟩ | ⟨_, rfl⟩
    · by_cases hac : a = c
      · exact hac ▸ hc
      · have hd := hca.depth_lt (Ne.symm hac)
        exact ih h' a ((build_below h').chain hal (by simp [leftChild]; omega)) hal hne
    · by_cases hac : a = c
      · exact hac ▸ hc
      · have hd := hca.depth_lt (Ne.symm hac)
        exact ih h' a ((build_below h').chain hal (by simp [rightChild]; omega)) hal hne
    · exact absurd (hal.antisymm hca) hne

theorem build_low {S : Set Leaf} {n : ℕ} {c l : Leaf} (h : l ∈ build S n c) :
    l.low = c.low ∨ ∃ a ∈ S, Below c a ∧ l.low = (rightChild a).low := by
  induction n generalizing c with
  | zero =>
    simp only [build, List.mem_singleton] at h
    exact Or.inl (h ▸ rfl)
  | succ n ih =>
    rcases mem_build_succ.mp h with ⟨hc, h | h⟩ | ⟨_, rfl⟩
    · rcases ih h with h | ⟨a, ha, hb, hl⟩
      · exact Or.inl (h.trans (leftChild_low c))
      · exact Or.inr ⟨a, ha, (below_leftChild c).trans hb, hl⟩
    · rcases ih h with h | ⟨a, ha, hb, hl⟩
      · exact Or.inr ⟨c, hc, Below.refl c, h⟩
      · exact Or.inr ⟨a, ha, (below_rightChild c).trans hb, hl⟩
    · exact Or.inl rfl

theorem build_depth {S : Set Leaf} {n : ℕ} {c l : Leaf} (h : l ∈ build S n c) :
    l = c ∨ ∃ a ∈ S, Below c a ∧ l.depth = a.depth + 1 := by
  induction n generalizing c with
  | zero =>
    simp only [build, List.mem_singleton] at h
    exact Or.inl h
  | succ n ih =>
    rcases mem_build_succ.mp h with ⟨hc, h | h⟩ | ⟨_, rfl⟩
    · rcases ih h with rfl | ⟨a, ha, hb, hl⟩
      · exact Or.inr ⟨c, hc, Below.refl c, rfl⟩
      · exact Or.inr ⟨a, ha, (below_leftChild c).trans hb, hl⟩
    · rcases ih h with rfl | ⟨a, ha, hb, hl⟩
      · exact Or.inr ⟨c, hc, Below.refl c, rfl⟩
      · exact Or.inr ⟨a, ha, (below_rightChild c).trans hb, hl⟩
    · exact Or.inl rfl

/-- The greedy tiling: bisect from `[0, 1]`, splitting rejected cells, with fuel `#Rejected`.
When `Rejected` is finite the fuel exceeds every rejected depth (`depth_lt_ncard`, which also
needs an admissible degree), so exactly the rejected cells are split. When it is infinite, as
for `p = 0`, `ncard` is `0` and the result is `[root]`: still a dyadic tiling
(`tiling_dyadic`), but acceptance and minimality are claimed only under finiteness. -/
def tiling (N : ℕ) (p : ℝ[X]) : List Leaf := build (Rejected N p) (Rejected N p).ncard root

theorem tiling_dyadic (N : ℕ) (p : ℝ[X]) : DyadicTiling (tiling N p) := by
  have h := build_contiguous (Rejected N p) (Rejected N p).ncard root
  rwa [root_low, root_high] at h

theorem tiling_accepts {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hfin : (Rejected N p).Finite) : ∀ l ∈ tiling N p, LeafPositive N p l := by
  intro l hl
  have hnot : l ∉ Rejected N p := by
    rcases build_stop hl with h | h
    · exact h
    · intro hr
      have := depth_lt_ncard hN hfin hr
      simp [root] at h
      omega
  by_contra hneg
  exact hnot ⟨below_root_iff.mp (build_below hl), hneg⟩

theorem tiling_depth (N : ℕ) (p : ℝ[X]) :
    ∀ l ∈ tiling N p, l = root ∨ ∃ a ∈ Rejected N p, l.depth = a.depth + 1 := by
  intro l hl
  rcases build_depth hl with h | ⟨a, ha, -, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, ha, hd⟩

end Greedy

open Greedy

/-- Rejection is closed under taking parents. -/
theorem rejected_parent {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {c : Leaf}
    (hc : c ∈ Rejected N p) (hd : 0 < c.depth) :
    (⟨c.depth - 1, c.index / 2⟩ : Leaf) ∈ Rejected N p :=
  rejected_of_below hN hc ⟨by simp, by simp [show c.depth - (c.depth - 1) = 1 by omega]⟩

/-- No leaf of an accepting dyadic tiling contains a rejected cell. -/
theorem rejected_not_within {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {leaves : List Leaf}
    (hacc : ∀ l ∈ leaves, LeafPositive N p l) {c : Leaf} (hc : c ∈ Rejected N p) {l : Leaf}
    (hl : l ∈ leaves) : ¬ (l.low ≤ c.low ∧ c.high ≤ l.high) :=
  fun h => hc.2 (leafPositive_sub hN (hacc l hl) h.1 h.2)

/-- Every rejected cell is a strict ancestor of two distinct leaves of an accepting dyadic
tiling, `l₁` below its left child `(depth + 1, 2 index)` and `l₂` below its right child
`(depth + 1, 2 index + 1)`. -/
theorem rejected_two_leaves {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hacc : ∀ l ∈ leaves, LeafPositive N p l) {c : Leaf}
    (hc : c ∈ Rejected N p) :
    ∃ l₁ ∈ leaves, ∃ l₂ ∈ leaves, l₁ ≠ l₂ ∧
      c.depth < l₁.depth ∧ l₁.index / 2 ^ (l₁.depth - c.depth) = c.index ∧
      c.depth < l₂.depth ∧ l₂.index / 2 ^ (l₂.depth - c.depth) = c.index ∧
      l₁.index / 2 ^ (l₁.depth - (c.depth + 1)) = 2 * c.index ∧
      l₂.index / 2 ^ (l₂.depth - (c.depth + 1)) = 2 * c.index + 1 := by
  obtain ⟨l₂, hl₂, hlow₂⟩ := exists_leaf_mid hN ht hacc hc
  obtain ⟨-, hd₂⟩ := below_of_low_eq_mid hlow₂
  have hb₂ : Below (rightChild c) l₂ := below_of_low_eq hlow₂ (by simp [rightChild]; omega)
  have hleft : (leftChild c).index < 2 ^ (leftChild c).depth := by
    simp only [leftChild, pow_succ]
    have := hc.1
    omega
  obtain ⟨l₁, hl₁, hlow₁, hhigh₁⟩ := contiguous_cover ht (rightChild_low_mem hleft)
  have hb₁ : Below (leftChild c) l₁ := by
    rcases eq_or_lt_of_le hlow₁ with heq | hlt
    · exact (below_of_low_eq_mid heq).1
    · have hb := below_of_mid_mem ⟨hlt, hhigh₁⟩
      by_cases hd : l₁.depth ≤ c.depth
      · exact absurd (hb.chain (below_leftChild c) hd).within
          (rejected_not_within hN hacc hc hl₁)
      · have h1 := hb.1
        simp only [leftChild] at h1
        have : l₁ = leftChild c := hb.eq_of_depth (by simp [leftChild]; omega)
        exact this ▸ Below.refl _
  have hc₁ := (below_leftChild c).trans hb₁
  have hc₂ := (below_rightChild c).trans hb₂
  have hd₁ : c.depth < l₁.depth := by
    have := hb₁.1
    simp only [leftChild] at this
    omega
  refine ⟨l₁, hl₁, l₂, hl₂, ?_, hd₁, hc₁.2, hd₂, hc₂.2, hb₁.2, hb₂.2⟩
  intro heq
  have hmid : (rightChild (leftChild c)).low < (rightChild c).low := by
    rw [grid_lt (low_self (rightChild (leftChild c)))
      (low_mul (rightChild c) (by simp [rightChild, leftChild] : _ ≤ _))]
    simp [rightChild, leftChild, pow_succ]
    omega
  rw [heq, hlow₂] at hlow₁
  linarith

/-- Lower bound for accepting dyadic tilings: the rejected cells are finite, there are at
least `1 + #rejected` leaves, and for each rejected cell some leaf is strictly deeper. -/
theorem accepting_length {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {leaves : List Leaf}
    (ht : DyadicTiling leaves) (hacc : ∀ l ∈ leaves, LeafPositive N p l) :
    (Rejected N p).Finite ∧ (Rejected N p).ncard + 1 ≤ leaves.length ∧
      ∀ c ∈ Rejected N p, ∃ l ∈ leaves, c.depth < l.depth := by
  obtain ⟨l₀, rest, rfl, h0, hpos⟩ := tiling_head ht
  have hrest : Contiguous l₀.high rest 1 := ht.2
  have hsub : (fun c => (rightChild c).low) '' Rejected N p ⊆ Leaf.low '' {l | l ∈ rest} := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨l, hl, hlow⟩ := exists_leaf_mid hN ht hacc hc
    rcases List.mem_cons.mp hl with rfl | hl
    · have := (rightChild_low_mem hc.1).1
      have hne : (rightChild c).low ≠ 0 := by
        intro h
        obtain ⟨-, hd⟩ := below_of_low_eq_mid (show root.low = (rightChild c).low by
          rw [root_low, h])
        simp [root] at hd
      exact absurd (hlow.symm.trans h0) hne
    · exact ⟨l, hl, hlow⟩
  have hinj : Set.InjOn (fun c => (rightChild c).low) (Rejected N p) :=
    fun _ _ _ _ h => rightChild_low_inj h
  have hfinrest : (Leaf.low '' {l | l ∈ rest}).Finite :=
    (List.finite_toSet rest).image _
  have hfin : (Rejected N p).Finite := Set.Finite.of_finite_image (hfinrest.subset hsub) hinj
  refine ⟨hfin, ?_, ?_⟩
  · have hle := Set.ncard_le_ncard hsub hfinrest
    rw [hinj.ncard_image, (contiguous_low_inj hrest).ncard_image,
      ncard_mem_list (contiguous_nodup hrest)] at hle
    simp only [List.length_cons]
    omega
  · intro c hc
    obtain ⟨l, hl, hlow⟩ := exists_leaf_mid hN ht hacc hc
    exact ⟨l, hl, (below_of_low_eq_mid hlow).2⟩

/-- Greedy bisection, when the rejected cells are finite: an accepting dyadic tiling with
exactly `1 + #rejected` leaves, of greatest depth `D` one more than the greatest rejected depth
(`0` if none), refined by every accepting dyadic tiling, each of which reaches depth `D`. -/
theorem greedy_tiling {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hfin : (Rejected N p).Finite) :
    DyadicTiling (Greedy.tiling N p) ∧ (∀ l ∈ Greedy.tiling N p, LeafPositive N p l) ∧
      (Greedy.tiling N p).length = (Rejected N p).ncard + 1 ∧
      (∃ D : ℕ, (∀ l ∈ Greedy.tiling N p, l.depth ≤ D) ∧
        (∃ l ∈ Greedy.tiling N p, l.depth = D) ∧
        (∀ c ∈ Rejected N p, c.depth < D) ∧
        (D = 0 ∨ ∃ c ∈ Rejected N p, D = c.depth + 1) ∧
        ∀ leaves : List Leaf, DyadicTiling leaves → (∀ l ∈ leaves, LeafPositive N p l) →
          ∃ l ∈ leaves, D ≤ l.depth) ∧
      ∀ leaves : List Leaf, DyadicTiling leaves → (∀ l ∈ leaves, LeafPositive N p l) →
        ∀ l ∈ leaves, ∃ g ∈ Greedy.tiling N p, g.low ≤ l.low ∧ l.high ≤ g.high := by
  have ht := tiling_dyadic N p
  have hacc := tiling_accepts hN hfin
  set G := Greedy.tiling N p with hG
  refine ⟨ht, hacc, ?_, ?_, ?_⟩
  · -- length: the leaves after the first start at midpoints of rejected cells
    refine le_antisymm ?_ (accepting_length hN ht hacc).2.1
    obtain ⟨l₀, rest, hL, h0, hpos⟩ := tiling_head ht
    have hrest : Contiguous l₀.high rest 1 := by
      have := ht
      rw [hL] at this
      exact this.2
    have hsub : Leaf.low '' {l | l ∈ rest} ⊆ (fun c => (rightChild c).low) '' Rejected N p := by
      rintro _ ⟨l, hl, rfl⟩
      have hlG : l ∈ G := by rw [hL]; exact List.mem_cons_of_mem _ hl
      rcases build_low hlG with h | ⟨a, ha, -, hlow⟩
      · exact absurd (h.trans root_low) (hpos l hl).ne'
      · exact ⟨a, ha, hlow.symm⟩
    have hinj : Set.InjOn (fun c => (rightChild c).low) (Rejected N p) :=
      fun _ _ _ _ h => rightChild_low_inj h
    have hle := Set.ncard_le_ncard hsub (hfin.image _)
    rw [(contiguous_low_inj hrest).ncard_image, ncard_mem_list (contiguous_nodup hrest),
      hinj.ncard_image] at hle
    rw [hL, List.length_cons]
    omega
  · -- depth
    set D := hfin.toFinset.sup (fun c => c.depth + 1)
    have hRD : ∀ c ∈ Rejected N p, c.depth < D := fun c hc =>
      Nat.lt_of_succ_le (Finset.le_sup (f := fun c => c.depth + 1)
        ((Set.Finite.mem_toFinset hfin).mpr hc))
    have hDR : D = 0 ∨ ∃ c ∈ Rejected N p, D = c.depth + 1 := by
      rcases hfin.toFinset.eq_empty_or_nonempty with he | hne
      · left
        simp only [D, he, Finset.sup_empty, bot_eq_zero]
      · right
        obtain ⟨c, hc, hcD⟩ := Finset.exists_mem_eq_sup _ hne (fun c => c.depth + 1)
        exact ⟨c, (Set.Finite.mem_toFinset hfin).mp hc, hcD⟩
    have hGD : ∀ l ∈ G, l.depth ≤ D := by
      intro l hl
      rcases tiling_depth N p l hl with rfl | ⟨a, ha, hd⟩
      · simp [root]
      · have := hRD a ha
        omega
    have hreach : ∀ leaves : List Leaf, DyadicTiling leaves →
        (∀ l ∈ leaves, LeafPositive N p l) → ∃ l ∈ leaves, D ≤ l.depth := by
      intro leaves hT hTacc
      rcases hDR with h | ⟨c, hc, hcD⟩
      · obtain ⟨l₀, rest, rfl, -, -⟩ := tiling_head hT
        exact ⟨l₀, List.mem_cons_self .., h ▸ Nat.zero_le _⟩
      · obtain ⟨l, hl, hd⟩ := (accepting_length hN hT hTacc).2.2 c hc
        exact ⟨l, hl, by omega⟩
    refine ⟨D, hGD, ?_, hRD, hDR, hreach⟩
    obtain ⟨l, hl, hd⟩ := hreach G ht hacc
    exact ⟨l, hl, le_antisymm (hGD l hl) hd⟩
  · -- refinement
    intro leaves hT hTacc l hl
    have hval := tiling_valid hT l hl
    obtain ⟨g, hg, hlow, hhigh⟩ := contiguous_cover ht (rightChild_low_mem hval)
    rcases eq_or_lt_of_le hlow with heq | hlt
    · exfalso
      obtain ⟨hb, hd⟩ := below_of_low_eq_mid heq
      have hrej := build_ancestors hg l (below_root_iff.mpr hval) hb
        (fun h => by rw [h] at hd; exact lt_irrefl _ hd)
      exact hrej.2 (hTacc l hl)
    · exact ⟨g, hg, (below_of_mid_mem ⟨hlt, hhigh⟩).within⟩

/-- For `p > 0` on `[0, 1]` and an admissible formal degree the rejected cells are finite, so
the greedy tiling exists. -/
theorem rejected_finite {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) : (Rejected N p).Finite := by
  obtain ⟨D, hD⟩ := uniform_complete p hpos
  exact (accepting_length hN (uniform_tiling D) (hD N hN)).1

/-- Minimality: the greedy leaf count is the least leaf count of an accepting dyadic tiling,
and it equals `1 + #rejected`. -/
theorem greedy_length_isLeast {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive N p l) ∧ leaves.length = n} (Greedy.tiling N p).length ∧
      (Greedy.tiling N p).length = (Rejected N p).ncard + 1 := by
  have hfin := rejected_finite hN hpos
  obtain ⟨ht, hacc, hlen, -⟩ := greedy_tiling hN hfin
  refine ⟨⟨⟨_, ht, hacc, rfl⟩, ?_⟩, hlen⟩
  rintro n ⟨leaves, hT, hTacc, rfl⟩
  rw [hlen]
  exact (accepting_length hN hT hTacc).2.1

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.rejected_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rejected_parent

/-- info: 'Navier.Semantics.UnitSign.rejected_not_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rejected_not_within

/-- info: 'Navier.Semantics.UnitSign.rejected_two_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rejected_two_leaves

/-- info: 'Navier.Semantics.UnitSign.accepting_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.accepting_length

/-- info: 'Navier.Semantics.UnitSign.greedy_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.greedy_tiling

/-- info: 'Navier.Semantics.UnitSign.rejected_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rejected_finite

/-- info: 'Navier.Semantics.UnitSign.greedy_length_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.greedy_length_isLeast
