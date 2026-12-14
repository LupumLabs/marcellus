import Navier.Semantics.UnitSign.Certificate
import Navier.Semantics.BernsteinSubdivision
import Mathlib.Order.Interval.Set.Infinite

/-! Rounded fixed-point leaf vectors. An integer vector `β` at scale `P` stands for the lower
bounds `β j / 2^P` of the normalized Bernstein coefficients `restricted N p low width`.
Midpoint subdivision runs de Casteljau with `⌊(x + y) / 2⌋` (`Int` division by `2` floors);
a cell is accepted when every entry is positive.

`left`, `right` and `cell` are the specification; `childVectors` computes both children from
one stored triangle, and `run`, the greedy verifier, uses it (`childVectors_eq`).

Invariants, by induction on the depth: the floor rows stay below the exact rows (soundness),
and each level adds at most `N / 2` units of error, since a child entry passes through at most
`N` halvings and each loses at most half a unit; a root error strictly below `e` stays
strictly below `e + N D / 2`. Every entry of every cell and every pairwise sum stays in the
range fixed by the root vector, so the root sets the word size of the coefficient arithmetic.
Depth and index are sized separately (`run_bounds`): a run from a valid cell at depth `D`
returns leaves of depth at most `D + fuel` and index below `2^depth`; from the root the fuel
alone bounds them. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

namespace Rounded

/-- One floor-rounded midpoint row. -/
def halve (v : ℕ → ℤ) : ℕ → ℤ := fun k => (v k + v (k + 1)) / 2

/-- Zero padding beyond index `N`. -/
def pad {N : ℕ} (β : Fin (N + 1) → ℤ) : ℕ → ℤ := fun k => if h : k < N + 1 then β ⟨k, h⟩ else 0

/-- Left child: entry `j` heads row `j` of the floor de Casteljau triangle. Specification:
evaluated as written it recomputes shared entries; `childVectors` stores the rows. -/
def left {N : ℕ} (β : Fin (N + 1) → ℤ) : Fin (N + 1) → ℤ := fun j => halve^[j.val] (pad β) 0

/-- Right child: entry `j` ends row `N - j`. -/
def right {N : ℕ} (β : Fin (N + 1) → ℤ) : Fin (N + 1) → ℤ :=
  fun j => halve^[N - j.val] (pad β) j.val

/-- The rounded vector of the dyadic cell `[a / 2^D, (a + 1) / 2^D]`: from the root `β`, the
splits follow the `D`-bit binary expansion of `a`, leading zeros included, most significant
bit first (`0` left, `1` right); the last split reads the parity of `a`. Meaningful for
`a < 2^D`. Specification, like `left` and `right`; `run` is the executable verifier. -/
def cell {N : ℕ} (β : Fin (N + 1) → ℤ) : ℕ → ℕ → Fin (N + 1) → ℤ
  | 0, _ => β
  | D + 1, a => if a % 2 = 0 then left (cell β D (a / 2)) else right (cell β D (a / 2))

/-- The rounded leaf test. -/
def Accepts {N : ℕ} (β : Fin (N + 1) → ℤ) : Prop := ∀ j, 0 < β j

instance {N : ℕ} (β : Fin (N + 1) → ℤ) : Decidable (Accepts β) :=
  inferInstanceAs (Decidable (∀ j, 0 < β j))

/-- The rounded verifier accepts every leaf of the list. -/
def Verifies {N : ℕ} (β : Fin (N + 1) → ℤ) (leaves : List Leaf) : Prop :=
  ∀ l ∈ leaves, Accepts (cell β l.depth l.index)

theorem cell_zero {N : ℕ} (β : Fin (N + 1) → ℤ) (a : ℕ) : cell β 0 a = β := rfl

theorem cell_even {N : ℕ} (β : Fin (N + 1) → ℤ) (D m : ℕ) :
    cell β (D + 1) (2 * m) = left (cell β D m) := by
  simp only [cell, Nat.mul_mod_right, if_true]
  congr 2
  omega

theorem cell_odd {N : ℕ} (β : Fin (N + 1) → ℤ) (D m : ℕ) :
    cell β (D + 1) (2 * m + 1) = right (cell β D m) := by
  simp only [cell, show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, if_false]
  congr 2
  omega

/-- One floor-rounded row on a stored list. -/
def halveRow (l : List ℤ) : List ℤ := List.zipWith (fun x y => (x + y) / 2) l l.tail

/-- The stored rows `0, ..., M` of the floor triangle of `l`. -/
def triangle : ℕ → List ℤ → List (List ℤ)
  | 0, l => [l]
  | M + 1, l => l :: triangle M (halveRow l)

/-- Both children from one stored triangle, `O(N^2)` halvings: entry `j` of the left child heads
row `j`, entry `j` of the right child ends row `N - j`. -/
def childVectors {N : ℕ} (β : Fin (N + 1) → ℤ) : (Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ) :=
  let rows := triangle N ((List.range (N + 1)).map (pad β))
  (fun j => (rows.getD j.val []).headD 0, fun j => (rows.getD (N - j.val) []).getLastD 0)

/-- The greedy rounded verifier with parent reuse: accept the cell, else recurse into both
children; `none` when a rejected cell is reached with no fuel left, or at once when an end
entry is nonpositive: children inherit end entries (`left_first`, `right_last`), so no leaf at
that end of the cell can be accepted. -/
def run {N : ℕ} : ℕ → ℕ → ℕ → (Fin (N + 1) → ℤ) → Option (List Leaf)
  | 0, D, a, v => if Accepts v then some [⟨D, a⟩] else none
  | fuel + 1, D, a, v =>
    if Accepts v then some [⟨D, a⟩] else
    if v 0 ≤ 0 ∨ v (Fin.last N) ≤ 0 then none else
      let c := childVectors v
      match run fuel (D + 1) (2 * a) c.1, run fuel (D + 1) (2 * a + 1) c.2 with
      | some l1, some l2 => some (l1 ++ l2)
      | _, _ => none

/-! Stored rows compute the specified children. -/

theorem halveRow_length (l : List ℤ) : (halveRow l).length = l.length - 1 := by
  simp only [halveRow, List.length_zipWith, List.length_tail]
  omega

theorem iterate_halveRow : ∀ (r : ℕ) (l : List ℤ) (f : ℕ → ℤ),
    (∀ k (hk : k < l.length), l[k] = f k) →
    (halveRow^[r] l).length = l.length - r ∧
      ∀ k (hk : k < (halveRow^[r] l).length), (halveRow^[r] l)[k] = halve^[r] f k
  | 0, l, f, h => ⟨rfl, h⟩
  | r + 1, l, f, h => by
    simp only [Function.iterate_succ_apply]
    have hstep : ∀ k (hk : k < (halveRow l).length), (halveRow l)[k] = halve f k := by
      intro k hk
      have hk' : k + 1 < l.length := by rw [halveRow_length] at hk; omega
      simp only [halveRow, List.getElem_zipWith, List.getElem_tail, halve]
      rw [h k (by omega), h (k + 1) hk']
    obtain ⟨hlen, hget⟩ := iterate_halveRow r (halveRow l) (halve f) hstep
    refine ⟨by rw [hlen, halveRow_length]; omega, hget⟩

theorem triangle_getD : ∀ (M r : ℕ) (l : List ℤ), r ≤ M →
    (triangle M l).getD r [] = halveRow^[r] l
  | 0, 0, _, _ => rfl
  | M + 1, 0, _, _ => rfl
  | M + 1, r + 1, l, h => by
    rw [triangle, List.getD_cons_succ, triangle_getD M r (halveRow l) (by omega),
      Function.iterate_succ_apply]

theorem headD_eq {l : List ℤ} (h : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons x xs => rfl

theorem getLastD_eq {l : List ℤ} (h : 0 < l.length) : l.getLastD 0 = l[l.length - 1] := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]

/-- The stored triangle computes the specified children. -/
theorem childVectors_eq {N : ℕ} (β : Fin (N + 1) → ℤ) :
    childVectors β = (left β, right β) := by
  set l := (List.range (N + 1)).map (pad β) with hl_def
  have hl : ∀ k (hk : k < l.length), l[k] = pad β k := by simp [l]
  have hlen : l.length = N + 1 := by simp [l]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
    obtain ⟨hlen', hget⟩ := iterate_halveRow j l (pad β) hl
    show ((triangle N l).getD j.val []).headD 0 = halve^[j.val] (pad β) 0
    rw [triangle_getD N j l hj, headD_eq (by omega), hget]
  · have hj : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
    obtain ⟨hlen', hget⟩ := iterate_halveRow (N - j) l (pad β) hl
    show ((triangle N l).getD (N - j.val) []).getLastD 0 = halve^[N - j.val] (pad β) j.val
    have hidx : (halveRow^[N - j.val] l).length - 1 = j.val := by rw [hlen', hlen]; omega
    rw [triangle_getD N (N - j) l (Nat.sub_le N j), getLastD_eq (by omega), hget, hidx]

/-- The left child keeps the first entry. -/
theorem left_first {N : ℕ} (v : Fin (N + 1) → ℤ) : left v 0 = v 0 := by
  simp [left, pad]

/-- The right child keeps the last entry. -/
theorem right_last {N : ℕ} (v : Fin (N + 1) → ℤ) : right v (Fin.last N) = v (Fin.last N) := by
  simp [right, pad]
  rfl

/-- Every cell on the left edge of a cell inherits its first entry, every cell on the right edge
its last: a nonpositive end entry is never accepted below. -/
theorem iterate_ends {N : ℕ} (v : Fin (N + 1) → ℤ) (k : ℕ) :
    (left^[k] v) 0 = v 0 ∧ (right^[k] v) (Fin.last N) = v (Fin.last N) := by
  induction k generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ⟨(ih (left v)).1.trans (left_first v), (ih (right v)).2.trans (right_last v)⟩

/-! Exact midpoint subdivision. -/

/-- Bernstein coefficients are determined by the polynomial function they denote. -/
theorem coefficients_unique {N : ℕ} {b c : Fin (N + 1) → ℝ}
    (h : ∀ x, ∑ k, b k * weight N k x = ∑ k, c k * weight N k x) : b = c := by
  let F : (Fin (N + 1) → ℝ) → ℝ[X] := fun b =>
    ∑ k : Fin (N + 1), C ((N.choose k : ℝ) * b k) * X ^ (k : ℕ)
  have hcoeff (b : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : (F b).coeff k = N.choose k * b k := by
    simp only [F]
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
    · intro hk
      exact absurd (mem_univ k) hk
  have heval (b : Fin (N + 1) → ℝ) (T : ℝ) (hT : 0 < T) :
      (F b).eval T = (1 + T) ^ N * ∑ k, b k * weight N k (T / (1 + T)) := by
    simp only [F]
    rw [mul_sum, eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
    have hT1 : 1 + T ≠ 0 := by linarith
    have hpow : (1 + T) ^ N = (1 + T) ^ (k : ℕ) * (1 + T) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    have h1 : 1 - T / (1 + T) = 1 / (1 + T) := by
      field_simp
      ring
    rw [eval_mul, eval_C, eval_pow, eval_X, weight_formula, h1, hpow, div_pow, one_div_pow]
    field_simp
  have hF : F b = F c := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0 : ℝ)).mono fun T hT => ?_
    have hT : (0 : ℝ) < T := hT
    simp only [Set.mem_setOf_eq]
    rw [heval b T hT, heval c T hT, h]
  funext k
  have hk := congrArg (fun q => q.coeff k) hF
  simp only [hcoeff] at hk
  have hc : (N.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  exact mul_left_cancel₀ hc hk

/-- Exact de Casteljau, left half: the unrounded child recurrence computes `restricted` on
`[low, low + width / 2]`. -/
theorem restricted_first_half {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    BernsteinSubdivision.first (restricted N p low width) = restricted N p low (width / 2) := by
  apply coefficients_unique
  intro x
  rw [BernsteinSubdivision.first_value, ← restricted_value hN, ← restricted_value hN]
  congr 1
  ring

/-- Exact de Casteljau, right half `[low + width / 2, low + width]`. -/
theorem restricted_second_half {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    BernsteinSubdivision.second (restricted N p low width) =
      restricted N p (low + width / 2) (width / 2) := by
  apply coefficients_unique
  intro x
  rw [BernsteinSubdivision.second_value, ← restricted_value hN, ← restricted_value hN]
  congr 1
  ring

/-! Floor rows against exact rows. -/

/-- Floor halving loses at most half a unit. -/
theorem halve_bounds (v : ℕ → ℤ) (k : ℕ) :
    2 * (halve v k : ℝ) ≤ v k + v (k + 1) ∧ (v k + v (k + 1) : ℝ) ≤ 2 * halve v k + 1 := by
  have h1 : 2 * halve v k ≤ v k + v (k + 1) := by unfold halve; omega
  have h2 : v k + v (k + 1) ≤ 2 * halve v k + 1 := by unfold halve; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem rows_succ (r : ℕ) (g : ℕ → ℝ) :
    CasteljauSubdivision.rows (1 / 2) (r + 1) g =
      CasteljauSubdivision.rows (1 / 2) r (CasteljauSubdivision.blend (1 / 2) g) := rfl

/-- Lower bounds survive the floor rows. -/
theorem iterate_lower (P : ℕ) : ∀ (r M : ℕ) (f : ℕ → ℤ) (g : ℕ → ℝ),
    (∀ k ≤ M + r, (f k : ℝ) ≤ 2 ^ P * g k) →
    ∀ k ≤ M, (halve^[r] f k : ℝ) ≤ 2 ^ P * CasteljauSubdivision.rows (1 / 2) r g k
  | 0, M, f, g, h, k, hk => h k (by omega)
  | r + 1, M, f, g, h, k, hk => by
    rw [Function.iterate_succ_apply, rows_succ]
    refine iterate_lower P r M (halve f) _ (fun i hi => ?_) k hk
    have hb := halve_bounds f i
    have h1 := h i (by omega)
    have h2 := h (i + 1) (by omega)
    simp only [CasteljauSubdivision.blend]
    linarith

/-- Each floor row adds at most half a unit of error; a strict input bound stays strict. -/
theorem iterate_error (P : ℕ) : ∀ (r M : ℕ) (E : ℝ) (f : ℕ → ℤ) (g : ℕ → ℝ),
    (∀ k ≤ M + r, 2 ^ P * g k - f k < E) →
    ∀ k ≤ M, 2 ^ P * CasteljauSubdivision.rows (1 / 2) r g k - halve^[r] f k < E + r / 2
  | 0, M, E, f, g, h, k, hk => by simpa [CasteljauSubdivision.rows] using h k (by omega)
  | r + 1, M, E, f, g, h, k, hk => by
    rw [Function.iterate_succ_apply, rows_succ]
    have hstep : ∀ i ≤ M + r,
        2 ^ P * CasteljauSubdivision.blend (1 / 2) g i - halve f i < E + 1 / 2 := by
      intro i hi
      have hb := halve_bounds f i
      have h1 := h i (by omega)
      have h2 := h (i + 1) (by omega)
      simp only [CasteljauSubdivision.blend]
      linarith
    have := iterate_error P r M (E + 1 / 2) (halve f) _ hstep k hk
    push_cast
    linarith

theorem first_eq_rows {N : ℕ} (b : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    BernsteinSubdivision.first b j =
      CasteljauSubdivision.rows (1 / 2) j (PascalConversion.padded b) 0 :=
  CasteljauSubdivision.triangle_value N j 0 _ (by omega)

theorem second_eq_rows {N : ℕ} (b : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    BernsteinSubdivision.second b j =
      CasteljauSubdivision.rows (1 / 2) (N - j) (PascalConversion.padded b) j :=
  CasteljauSubdivision.triangle_value N (N - j) j _ (by omega)

theorem pad_eq {N : ℕ} (β : Fin (N + 1) → ℤ) {k : ℕ} (hk : k ≤ N) :
    pad β k = β ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [pad, Nat.lt_succ_of_le hk]

theorem padded_eq {N : ℕ} (b : Fin (N + 1) → ℝ) {k : ℕ} (hk : k ≤ N) :
    PascalConversion.padded b k = b ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [PascalConversion.padded, Nat.lt_succ_of_le hk]

theorem left_lower {N P : ℕ} {β : Fin (N + 1) → ℤ} {b : Fin (N + 1) → ℝ}
    (h : ∀ j, (β j : ℝ) ≤ 2 ^ P * b j) (j : Fin (N + 1)) :
    (left β j : ℝ) ≤ 2 ^ P * BernsteinSubdivision.first b j := by
  rw [first_eq_rows]
  refine iterate_lower P j 0 _ _ (fun k hk => ?_) 0 le_rfl
  have hk' : k ≤ N := by omega
  rw [pad_eq β hk', padded_eq b hk']
  exact h _

theorem right_lower {N P : ℕ} {β : Fin (N + 1) → ℤ} {b : Fin (N + 1) → ℝ}
    (h : ∀ j, (β j : ℝ) ≤ 2 ^ P * b j) (j : Fin (N + 1)) :
    (right β j : ℝ) ≤ 2 ^ P * BernsteinSubdivision.second b j := by
  rw [second_eq_rows]
  refine iterate_lower P (N - j) j _ _ (fun k hk => ?_) j le_rfl
  have hk' : k ≤ N := by omega
  rw [pad_eq β hk', padded_eq b hk']
  exact h _

theorem left_error {N P : ℕ} {β : Fin (N + 1) → ℤ} {b : Fin (N + 1) → ℝ} {E : ℝ}
    (h : ∀ j, 2 ^ P * b j - β j < E) (j : Fin (N + 1)) :
    2 ^ P * BernsteinSubdivision.first b j - left β j < E + N / 2 := by
  rw [first_eq_rows]
  have hj : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hroot : ∀ k ≤ 0 + j.val, 2 ^ P * PascalConversion.padded b k - pad β k < E := by
    intro k hk
    have hk' : k ≤ N := by omega
    rw [pad_eq β hk', padded_eq b hk']
    exact h _
  have := iterate_error P j 0 E (pad β) (PascalConversion.padded b) hroot 0 le_rfl
  simp only [left]
  linarith

theorem right_error {N P : ℕ} {β : Fin (N + 1) → ℤ} {b : Fin (N + 1) → ℝ} {E : ℝ}
    (h : ∀ j, 2 ^ P * b j - β j < E) (j : Fin (N + 1)) :
    2 ^ P * BernsteinSubdivision.second b j - right β j < E + N / 2 := by
  rw [second_eq_rows]
  have hj : ((N - j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N j
  have hroot : ∀ k ≤ j.val + (N - j.val),
      2 ^ P * PascalConversion.padded b k - pad β k < E := by
    intro k hk
    have hk' : k ≤ N := by omega
    rw [pad_eq β hk', padded_eq b hk']
    exact h _
  have := iterate_error P (N - j) j E (pad β) (PascalConversion.padded b) hroot j le_rfl
  simp only [right]
  linarith

/-! Cells. -/

theorem low_even (D m : ℕ) :
    ((2 * m : ℕ) : ℝ) / 2 ^ (D + 1) = (m : ℝ) / 2 ^ D := by
  rw [pow_succ]
  push_cast
  field_simp

theorem low_odd (D m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (D + 1) = (m : ℝ) / 2 ^ D + 1 / 2 ^ D / 2 := by
  rw [pow_succ]
  push_cast
  field_simp

theorem width_succ (D : ℕ) : (1 : ℝ) / 2 ^ (D + 1) = 1 / 2 ^ D / 2 := by
  rw [pow_succ]
  field_simp

/-- Induction along the bits of a cell index: a property of the root that both rounded
children inherit, on the matching exact halves, holds on every cell. -/
theorem cell_induction {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ}
    (R : ℕ → (Fin (N + 1) → ℤ) → (Fin (N + 1) → ℝ) → Prop) (h0 : R 0 β (restricted N p 0 1))
    (hl : ∀ D v b, R D v b → R (D + 1) (left v) (BernsteinSubdivision.first b))
    (hr : ∀ D v b, R D v b → R (D + 1) (right v) (BernsteinSubdivision.second b)) :
    ∀ D a, a < 2 ^ D → R D (cell β D a) (restricted N p ((a : ℝ) / 2 ^ D) (1 / 2 ^ D))
  | 0, a, ha => by
    obtain rfl : a = 0 := by simpa using ha
    simpa [cell] using h0
  | D + 1, a, ha => by
    have ha' : a / 2 < 2 ^ D := by rw [pow_succ] at ha; omega
    have hpar := cell_induction hN R h0 hl hr D (a / 2) ha'
    rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
    · rw [cell_even, low_even, width_succ, ← restricted_first_half hN]
      have hm : 2 * m / 2 = m := by omega
      rw [hm] at hpar
      exact hl _ _ _ hpar
    · rw [cell_odd, low_odd, width_succ, ← restricted_second_half hN]
      have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hpar
      exact hr _ _ _ hpar

/-- Soundness invariant: a coefficientwise lower bound at the root is one on every cell. -/
theorem cell_lower {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ}
    (hβ : ∀ j, (β j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j) (D a : ℕ) (ha : a < 2 ^ D)
    (j : Fin (N + 1)) :
    (cell β D a j : ℝ) ≤ 2 ^ P * restricted N p ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) j :=
  cell_induction hN (fun _ v b => ∀ j, (v j : ℝ) ≤ 2 ^ P * b j) hβ
    (fun _ _ _ h => left_lower h) (fun _ _ _ h => right_lower h) D a ha j

/-- Error invariant: each level adds at most `N / 2` units to a strict root bound. -/
theorem cell_error {N P : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {β : Fin (N + 1) → ℤ} {e : ℝ}
    (hβ : ∀ j, 2 ^ P * restricted N p 0 1 j - β j < e) (D a : ℕ) (ha : a < 2 ^ D)
    (j : Fin (N + 1)) :
    2 ^ P * restricted N p ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) j - cell β D a j < e + N * D / 2 := by
  refine cell_induction hN (fun D v b => ∀ j, 2 ^ P * b j - v j < e + N * D / 2)
    (by simpa using hβ) (fun D v b h j => ?_) (fun D v b h j => ?_) D a ha j
  · have := left_error h j
    push_cast
    linarith
  · have := right_error h j
    push_cast
    linarith

/-! The greedy run. -/

theorem leaf_singleton {N : ℕ} {β : Fin (N + 1) → ℤ} {D a : ℕ}
    (h : Accepts (cell β D a)) :
    Contiguous (Leaf.low ⟨D, a⟩) [⟨D, a⟩] (Leaf.high ⟨D, a⟩) ∧ Verifies β [⟨D, a⟩] := by
  refine ⟨⟨rfl, rfl⟩, fun l hl => ?_⟩
  rw [List.mem_singleton] at hl
  subst hl
  exact h

/-- What a successful run returns: leaves laid end to end over the start cell, each accepted
by the rounded test on its own cell vector. -/
theorem run_sound {N : ℕ} {β : Fin (N + 1) → ℤ} : ∀ (fuel D a : ℕ) (leaves : List Leaf),
    run fuel D a (cell β D a) = some leaves →
      Contiguous (Leaf.low ⟨D, a⟩) leaves (Leaf.high ⟨D, a⟩) ∧ Verifies β leaves
  | 0, D, a, leaves, h => by
    simp only [run] at h
    split_ifs at h with hacc
    cases h
    exact leaf_singleton hacc
  | fuel + 1, D, a, leaves, h => by
    simp only [run] at h
    split_ifs at h with hacc hend
    · cases h
      exact leaf_singleton hacc
    · rw [childVectors_eq, ← cell_even, ← cell_odd] at h
      rcases h1 : run fuel (D + 1) (2 * a) (cell β (D + 1) (2 * a)) with _ | l1 <;>
        rcases h2 : run fuel (D + 1) (2 * a + 1) (cell β (D + 1) (2 * a + 1)) with _ | l2 <;>
        simp only [h1, h2, reduceCtorEq, Option.some.injEq] at h
      subst h
      obtain ⟨c1, v1⟩ := run_sound fuel (D + 1) (2 * a) l1 h1
      obtain ⟨c2, v2⟩ := run_sound fuel (D + 1) (2 * a + 1) l2 h2
      have e1 : Leaf.low ⟨D + 1, 2 * a⟩ = Leaf.low ⟨D, a⟩ := low_even D a
      have e2 : Leaf.high ⟨D + 1, 2 * a⟩ = Leaf.low ⟨D + 1, 2 * a + 1⟩ := by
        simp only [Leaf.high, Leaf.low, Leaf.width]
        rw [low_even, low_odd, width_succ]
      have e3 : Leaf.high ⟨D + 1, 2 * a + 1⟩ = Leaf.high ⟨D, a⟩ := by
        simp only [Leaf.high, Leaf.low, Leaf.width]
        rw [low_odd, width_succ]
        ring
      rw [e1, e2] at c1
      rw [e3] at c2
      refine ⟨c1.append c2, fun l hl => ?_⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact v1 l hl
      · exact v2 l hl

/-- A successful run from the root returns an accepted dyadic tiling. -/
theorem run_tiling {N : ℕ} {β : Fin (N + 1) → ℤ} {fuel : ℕ} {leaves : List Leaf}
    (h : run fuel 0 0 β = some leaves) : DyadicTiling leaves ∧ Verifies β leaves := by
  have := run_sound fuel 0 0 leaves h
  simpa [DyadicTiling, Leaf.low, Leaf.high, Leaf.width] using this

/-- Coordinates of a run: leaves of a run from a valid cell at depth `D` have depth between `D`
and `D + fuel` and index below `2^depth`. -/
theorem run_bounds {N : ℕ} : ∀ (fuel D a : ℕ) (v : Fin (N + 1) → ℤ) (leaves : List Leaf),
    a < 2 ^ D → run fuel D a v = some leaves →
      ∀ l ∈ leaves, D ≤ l.depth ∧ l.depth ≤ D + fuel ∧ l.index < 2 ^ l.depth
  | 0, D, a, v, leaves, ha, h, l, hl => by
    simp only [run] at h
    split_ifs at h
    cases h
    rw [List.mem_singleton] at hl
    subst hl
    exact ⟨le_rfl, le_rfl, ha⟩
  | fuel + 1, D, a, v, leaves, ha, h, l, hl => by
    simp only [run] at h
    split_ifs at h
    · cases h
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨le_rfl, Nat.le_add_right D _, ha⟩
    · have h1 : 2 * a < 2 ^ (D + 1) := by rw [pow_succ]; omega
      have h2 : 2 * a + 1 < 2 ^ (D + 1) := by rw [pow_succ]; omega
      rcases e1 : run fuel (D + 1) (2 * a) (childVectors v).1 with _ | l1 <;>
        rcases e2 : run fuel (D + 1) (2 * a + 1) (childVectors v).2 with _ | l2 <;>
        simp only [e1, e2, reduceCtorEq, Option.some.injEq] at h
      subst h
      rcases List.mem_append.mp hl with hl | hl
      · have := run_bounds fuel (D + 1) (2 * a) _ l1 h1 e1 l hl
        omega
      · have := run_bounds fuel (D + 1) (2 * a + 1) _ l2 h2 e2 l hl
        omega

/-! Word range. -/

theorem iterate_range {m M : ℤ} : ∀ (r K : ℕ) (f : ℕ → ℤ), (∀ k ≤ K + r, m ≤ f k ∧ f k ≤ M) →
    ∀ k ≤ K, m ≤ halve^[r] f k ∧ halve^[r] f k ≤ M
  | 0, K, f, h, k, hk => h k (by omega)
  | r + 1, K, f, h, k, hk => by
    rw [Function.iterate_succ_apply]
    refine iterate_range r K (halve f) (fun i hi => ?_) k hk
    have h1 := h i (by omega)
    have h2 := h (i + 1) (by omega)
    unfold halve
    omega

/-- Every row entry of the floor triangle of `v` lies in a range that holds `v`. -/
theorem rows_range {N : ℕ} {m M : ℤ} {v : Fin (N + 1) → ℤ} (hv : ∀ j, m ≤ v j ∧ v j ≤ M)
    {r k : ℕ} (hrk : k + r ≤ N) : m ≤ halve^[r] (pad v) k ∧ halve^[r] (pad v) k ≤ M :=
  iterate_range r k _ (fun i hi => by rw [pad_eq v (by omega)]; exact hv _) k le_rfl

theorem left_range {N : ℕ} {m M : ℤ} {v : Fin (N + 1) → ℤ} (hv : ∀ j, m ≤ v j ∧ v j ≤ M)
    (j : Fin (N + 1)) : m ≤ left v j ∧ left v j ≤ M :=
  rows_range hv (by omega)

theorem right_range {N : ℕ} {m M : ℤ} {v : Fin (N + 1) → ℤ} (hv : ∀ j, m ≤ v j ∧ v j ≤ M)
    (j : Fin (N + 1)) : m ≤ right v j ∧ right v j ≤ M :=
  rows_range hv (by omega)

/-- Every cell vector lies in a range that holds the root. -/
theorem cell_range {N : ℕ} {m M : ℤ} {β : Fin (N + 1) → ℤ} (hβ : ∀ j, m ≤ β j ∧ β j ≤ M) :
    ∀ D a j, m ≤ cell β D a j ∧ cell β D a j ≤ M
  | 0, _, j => hβ j
  | D + 1, a, j => by
    simp only [cell]
    split_ifs
    · exact left_range (cell_range hβ D (a / 2)) j
    · exact right_range (cell_range hβ D (a / 2)) j

/-- Width: every value the verifier forms, on every cell, row entries and the pairwise sums
fed to the halving, lies in `[2 m, 2 M]` when the root lies in `[m, M]` with `m ≤ 0 ≤ M`. -/
theorem intermediate_range {N : ℕ} {m M : ℤ} (hm : m ≤ 0) (hM : 0 ≤ M) {β : Fin (N + 1) → ℤ}
    (hβ : ∀ j, m ≤ β j ∧ β j ≤ M) (D a r k : ℕ) (hrk : k + r ≤ N) :
    (2 * m ≤ halve^[r] (pad (cell β D a)) k ∧ halve^[r] (pad (cell β D a)) k ≤ 2 * M) ∧
      (k + r + 1 ≤ N → 2 * m ≤ halve^[r] (pad (cell β D a)) k +
        halve^[r] (pad (cell β D a)) (k + 1) ∧ halve^[r] (pad (cell β D a)) k +
        halve^[r] (pad (cell β D a)) (k + 1) ≤ 2 * M) := by
  have h1 := rows_range (cell_range hβ D a) hrk
  refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
  have h2 := rows_range (cell_range hβ D a) (r := r) (k := k + 1) (by omega)
  omega

/-! Tilings. -/

theorem Contiguous.bounds {start stop : ℝ} {leaves : List Leaf}
    (h : Contiguous start leaves stop) :
    start ≤ stop ∧ ∀ l ∈ leaves, start ≤ l.low ∧ l.high ≤ stop := by
  induction leaves generalizing start with
  | nil => exact ⟨le_of_eq h, by simp⟩
  | cons l rest ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hs, hr⟩ := ih h2
    have hw : l.low ≤ l.high := by
      unfold Leaf.high
      linarith [l.width_pos]
    refine ⟨by linarith, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h1.ge, hs⟩
    · have := hr m hm
      exact ⟨by linarith [this.1], this.2⟩

/-- Leaves of a dyadic tiling of `[0, 1]` lie in `[0, 1]`. -/
theorem tiling_index {leaves : List Leaf} (h : DyadicTiling leaves) {l : Leaf}
    (hl : l ∈ leaves) : l.index < 2 ^ l.depth := by
  have hhigh := ((Contiguous.bounds h).2 l hl).2
  rw [Leaf.high_eq, div_le_one (by positivity)] at hhigh
  have : ((l.index + 1 : ℕ) : ℝ) ≤ ((2 ^ l.depth : ℕ) : ℝ) := by push_cast; linarith
  have := Nat.cast_le.mp this
  omega

theorem tiling_sub {leaves : List Leaf} (h : DyadicTiling leaves) {l : Leaf} (hl : l ∈ leaves) :
    0 ≤ l.low ∧ l.high ≤ 1 :=
  (Contiguous.bounds h).2 l hl

/-! A concrete root: the floor of the exact rational Bernstein coefficient at scale `P`, from
integer power coefficients `c`. Uses `C(j, i) / C(N, i) = C(j, i) i! (N - i)! / N!`. -/

/-- `⌊2^P b_j⌋` for `b_j = ∑ c_i C(j, i) / C(N, i)`, computed in integers. -/
def floorRoot (N P : ℕ) (c : Fin (N + 1) → ℤ) (j : Fin (N + 1)) : ℤ :=
  2 ^ P * (∑ i : Fin (N + 1),
    c i * ((j.val.choose i.val * (i.val.factorial * (N - i.val).factorial) : ℕ) : ℤ)) /
    (N.factorial : ℤ)

theorem bernstein_integer {N : ℕ} {p : ℝ[X]} {c : Fin (N + 1) → ℤ}
    (hc : ∀ i : Fin (N + 1), p.coeff i = c i) (j : Fin (N + 1)) :
    restricted N p 0 1 j = ((∑ i : Fin (N + 1),
      c i * ((j.val.choose i.val * (i.val.factorial * (N - i.val).factorial) : ℕ) : ℤ) : ℤ) :
        ℝ) / N.factorial := by
  rw [restricted_unit, bernstein, controls, eq_div_iff (by positivity), sum_mul]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  have hf : (N.choose i.val : ℝ) * i.val.factorial * (N - i.val).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hpos : (N.choose i.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [powers, hc i, ← hf]
  field_simp

/-- The floor root is admissible with error below one unit. -/
theorem floorRoot_bounds {N P : ℕ} {p : ℝ[X]} {c : Fin (N + 1) → ℤ}
    (hc : ∀ i : Fin (N + 1), p.coeff i = c i) (j : Fin (N + 1)) :
    (floorRoot N P c j : ℝ) ≤ 2 ^ P * restricted N p 0 1 j ∧
      2 ^ P * restricted N p 0 1 j - floorRoot N P c j < 1 := by
  rw [bernstein_integer hc]
  set S : ℤ := ∑ i : Fin (N + 1),
    c i * ((j.val.choose i.val * (i.val.factorial * (N - i.val).factorial) : ℕ) : ℤ)
  have hF : (0 : ℤ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hq := Int.mul_ediv_add_emod (2 ^ P * S) (N.factorial : ℤ)
  have h0 := Int.emod_nonneg (2 ^ P * S) hF.ne'
  have h1 := Int.emod_lt_of_pos (2 ^ P * S) hF
  have hlo : (N.factorial : ℤ) * floorRoot N P c j ≤ 2 ^ P * S := by
    simp only [floorRoot, S] at hq h0 ⊢
    linarith
  have hhi : 2 ^ P * S < (N.factorial : ℤ) * floorRoot N P c j + N.factorial := by
    simp only [floorRoot, S] at hq h1 ⊢
    linarith
  have hFr : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hlo' : (N.factorial : ℝ) * floorRoot N P c j ≤ 2 ^ P * S := by exact_mod_cast hlo
  have hhi' : 2 ^ P * (S : ℝ) < N.factorial * floorRoot N P c j + N.factorial := by
    exact_mod_cast hhi
  rw [mul_div_assoc']
  constructor
  · rw [le_div_iff₀ hFr]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hFr]
    linarith

end Rounded

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Rounded.restricted_first_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.restricted_first_half

/-- info: 'Navier.Semantics.UnitSign.Rounded.restricted_second_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.restricted_second_half

/-- info: 'Navier.Semantics.UnitSign.Rounded.cell_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.cell_lower

/-- info: 'Navier.Semantics.UnitSign.Rounded.cell_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.cell_error

/-- info: 'Navier.Semantics.UnitSign.Rounded.intermediate_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.intermediate_range

/-- info: 'Navier.Semantics.UnitSign.Rounded.floorRoot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.floorRoot_bounds

/-- info: 'Navier.Semantics.UnitSign.Rounded.childVectors_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.childVectors_eq

/-- info: 'Navier.Semantics.UnitSign.Rounded.run_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.run_tiling

/-- info: 'Navier.Semantics.UnitSign.Rounded.run_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Rounded.run_bounds
