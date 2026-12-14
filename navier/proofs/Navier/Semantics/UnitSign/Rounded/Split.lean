import Navier.Semantics.UnitSign.Rounded.Model

/-! One extra bisection. Exact de Casteljau rows are averages with nonnegative weights, so a
row entry is at least `2^(-r)` times its first and its last input when all inputs are
nonnegative; children of a cell with nonnegative coefficients inherit a positive end value in
every entry. Splitting every leaf of a tiling once keeps it a tiling. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

namespace Rounded

theorem rows_ge_first : ∀ (r k : ℕ) (g : ℕ → ℝ), (∀ i, k ≤ i → i ≤ k + r → 0 ≤ g i) →
    g k / 2 ^ r ≤ CasteljauSubdivision.rows (1 / 2) r g k
  | 0, k, g, _ => by simp [CasteljauSubdivision.rows]
  | r + 1, k, g, h => by
    rw [rows_succ]
    have hrec := rows_ge_first r k (CasteljauSubdivision.blend (1 / 2) g) (fun i hi1 hi2 => by
      have h1 := h i hi1 (by omega)
      have h2 := h (i + 1) (by omega) (by omega)
      simp only [CasteljauSubdivision.blend]
      linarith)
    have hk := h (k + 1) (by omega) (by omega)
    have hp : (0 : ℝ) < 2 ^ r := by positivity
    have hle : g k / 2 ≤ CasteljauSubdivision.blend (1 / 2) g k := by
      simp only [CasteljauSubdivision.blend]
      linarith
    calc g k / 2 ^ (r + 1) = g k / 2 / 2 ^ r := by rw [pow_succ]; ring
      _ ≤ CasteljauSubdivision.blend (1 / 2) g k / 2 ^ r := by gcongr
      _ ≤ _ := hrec

theorem rows_ge_last : ∀ (r k : ℕ) (g : ℕ → ℝ), (∀ i, k ≤ i → i ≤ k + r → 0 ≤ g i) →
    g (k + r) / 2 ^ r ≤ CasteljauSubdivision.rows (1 / 2) r g k
  | 0, k, g, _ => by simp [CasteljauSubdivision.rows]
  | r + 1, k, g, h => by
    rw [rows_succ]
    have hrec := rows_ge_last r k (CasteljauSubdivision.blend (1 / 2) g) (fun i hi1 hi2 => by
      have h1 := h i hi1 (by omega)
      have h2 := h (i + 1) (by omega) (by omega)
      simp only [CasteljauSubdivision.blend]
      linarith)
    have hk := h (k + r) (by omega) (by omega)
    have hp : (0 : ℝ) < 2 ^ r := by positivity
    have hle : g (k + (r + 1)) / 2 ≤ CasteljauSubdivision.blend (1 / 2) g (k + r) := by
      simp only [CasteljauSubdivision.blend, show k + (r + 1) = k + r + 1 by omega]
      linarith
    calc g (k + (r + 1)) / 2 ^ (r + 1) = g (k + (r + 1)) / 2 / 2 ^ r := by rw [pow_succ]; ring
      _ ≤ CasteljauSubdivision.blend (1 / 2) g (k + r) / 2 ^ r := by gcongr
      _ ≤ _ := hrec

theorem first_ge {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ k, 0 ≤ b k) (j : Fin (N + 1)) :
    b 0 / 2 ^ (j : ℕ) ≤ BernsteinSubdivision.first b j := by
  rw [first_eq_rows]
  have h := rows_ge_first j 0 (PascalConversion.padded b) (fun i _ hi => by
    rw [padded_eq b (by omega)]
    exact hb _)
  rwa [padded_eq b (Nat.zero_le N)] at h

theorem second_ge {N : ℕ} {b : Fin (N + 1) → ℝ} (hb : ∀ k, 0 ≤ b k) (j : Fin (N + 1)) :
    b (Fin.last N) / 2 ^ (N - j) ≤ BernsteinSubdivision.second b j := by
  rw [second_eq_rows]
  have h := rows_ge_last (N - j) j (PascalConversion.padded b) (fun i _ hi => by
    rw [padded_eq b (by omega)]
    exact hb _)
  rw [padded_eq b (by omega)] at h
  convert h using 3
  ext
  simp only [Fin.val_last]
  omega

/-- The two children of a leaf. -/
def children (l : Leaf) : List Leaf :=
  [⟨l.depth + 1, 2 * l.index⟩, ⟨l.depth + 1, 2 * l.index + 1⟩]

/-- Every leaf split once. -/
def split (leaves : List Leaf) : List Leaf := leaves.flatMap children

theorem child_left_low (l : Leaf) : (⟨l.depth + 1, 2 * l.index⟩ : Leaf).low = l.low :=
  low_even l.depth l.index

theorem child_right_low (l : Leaf) :
    (⟨l.depth + 1, 2 * l.index + 1⟩ : Leaf).low = l.low + l.width / 2 :=
  low_odd l.depth l.index

theorem child_width (l : Leaf) (i : ℕ) : (⟨l.depth + 1, i⟩ : Leaf).width = l.width / 2 :=
  width_succ l.depth

theorem split_contiguous {start stop : ℝ} {leaves : List Leaf}
    (h : Contiguous start leaves stop) : Contiguous start (split leaves) stop := by
  induction leaves generalizing start with
  | nil => exact h
  | cons l rest ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨(child_left_low l).trans h1, ?_, ?_⟩
    · rw [child_right_low, Leaf.high, child_left_low, child_width]
    · have hh : (⟨l.depth + 1, 2 * l.index + 1⟩ : Leaf).high = l.high := by
        rw [Leaf.high, Leaf.high, child_right_low, child_width]
        ring
      rw [hh]
      exact ih h2

theorem split_tiling {leaves : List Leaf} (h : DyadicTiling leaves) :
    DyadicTiling (split leaves) :=
  split_contiguous h

theorem split_length (leaves : List Leaf) : (split leaves).length = 2 * leaves.length := by
  induction leaves with
  | nil => rfl
  | cons l rest ih =>
    simp only [split, List.flatMap_cons, List.length_append, children, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]
    ring

theorem mem_split {leaves : List Leaf} {m : Leaf} :
    m ∈ split leaves ↔ ∃ l ∈ leaves,
      m = ⟨l.depth + 1, 2 * l.index⟩ ∨ m = ⟨l.depth + 1, 2 * l.index + 1⟩ := by
  simp [split, children]

end Rounded

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Rounded.first_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.first_ge

/-- info: 'Navier.Semantics.UnitSign.Rounded.second_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.second_ge

/-- info: 'Navier.Semantics.UnitSign.Rounded.split_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.split_tiling
