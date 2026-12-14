import Navier.Semantics.PolynomialRestriction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite

/-! Bernstein coefficients of a real polynomial at a formal degree, on `[0, 1]` and on an
affine subinterval, the checker test on one interval, dyadic leaves and tilings.

The formal degree `N` is supplied by the certificate. Coefficients above `N` are dropped, so
every value statement assumes `p.natDegree ≤ N`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

/-- Power coefficients of `p` read at formal degree `N`. -/
def powers (N : ℕ) (p : ℝ[X]) : Fin (N + 1) → ℝ := fun i => p.coeff i

/-- Bernstein coefficients of `p` at formal degree `N` on `[0, 1]`. -/
def bernstein (N : ℕ) (p : ℝ[X]) : Fin (N + 1) → ℝ := controls (powers N p)

/-- Bernstein coefficients at formal degree `N` of `p` restricted to `[low, low + width]`:
Taylor shift by `restrictAxis`, then the power to Bernstein map `controls`. -/
def restricted (N : ℕ) (p : ℝ[X]) (low width : ℝ) : Fin (N + 1) → ℝ :=
  controls (restrictAxis (powers N p) low width)

theorem eval_powers {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (x : ℝ) :
    p.eval x = ∑ i, powers N p i * x ^ i.val := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN), ← Fin.sum_univ_eq_sum_range
    (fun i => p.coeff i * x ^ i)]
  rfl

theorem bernstein_value {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (x : ℝ) :
    p.eval x = ∑ k, bernstein N p k * weight N k x := by
  rw [bernstein, controls_value, eval_powers hN]

theorem restricted_value {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width x : ℝ) :
    p.eval (low + width * x) = ∑ k, restricted N p low width k * weight N k x := by
  rw [restricted, controls_value, restrictAxis_value, eval_powers hN]

theorem restricted_unit (N : ℕ) (p : ℝ[X]) : restricted N p 0 1 = bernstein N p := by
  funext k
  unfold restricted bernstein
  congr 1
  funext j
  unfold restrictAxis
  rw [Finset.sum_eq_single j]
  · simp [powers]
  · intro i _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [Nat.sub_ne_zero_of_lt h]
  · simp

/-- The first coefficient is the value at the left end. -/
theorem restricted_first {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    restricted N p low width 0 = p.eval low := by
  have h := restricted_value hN low width 0
  rw [mul_zero, add_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp [weight_formula]
  · intro k _ hk
    rw [weight_formula, zero_pow (Fin.val_ne_iff.mpr hk), mul_zero, zero_mul, mul_zero]
  · simp

/-- The last coefficient is the value at the right end. -/
theorem restricted_last {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    restricted N p low width (Fin.last N) = p.eval (low + width) := by
  have h := restricted_value hN low width 1
  rw [mul_one] at h
  rw [h, Finset.sum_eq_single (Fin.last N)]
  · simp [weight_formula]
  · intro k _ hk
    have hk' : k.val < N := Fin.val_lt_last hk
    rw [weight_formula, sub_self, zero_pow (by omega), mul_zero, mul_zero]
  · simp

/-- The checker test on `[low, low + width]`: every coefficient nonnegative, the first and
the last positive. -/
def Passes (N : ℕ) (p : ℝ[X]) (low width : ℝ) : Prop :=
  (∀ k, 0 ≤ restricted N p low width k) ∧ 0 < restricted N p low width 0 ∧
    0 < restricted N p low width (Fin.last N)

theorem weight_zero (N : ℕ) (x : ℝ) : weight N 0 x = (1 - x) ^ N := by
  simp [weight_formula]

theorem weight_last (N : ℕ) (x : ℝ) : weight N N x = x ^ N := by
  simp [weight_formula]

theorem weight_pos (N : ℕ) (k : Fin (N + 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < weight N k x := by
  rw [weight_formula]
  have hc : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h0 := hx.1
  positivity

/-- T1, leaf soundness: a passing interval carries a positive polynomial on its closure. -/
theorem passes_pos {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {low width : ℝ}
    (h : Passes N p low width) : ∀ u ∈ Set.Icc low (low + width), 0 < p.eval u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := affine_coordinate low (low + width) u hu
  rw [add_sub_cancel_left, restricted_value hN]
  have hterm (k : Fin (N + 1)) : 0 ≤ restricted N p low width k * weight N k x :=
    mul_nonneg (h.1 k) (weight_nonneg N k hx)
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · refine Finset.sum_pos' (fun k _ => hterm k) ⟨Fin.last N, mem_univ _, ?_⟩
    rw [Fin.val_last, weight_last, hx1, one_pow, mul_one]
    exact h.2.2
  · refine Finset.sum_pos' (fun k _ => hterm k) ⟨0, mem_univ _, ?_⟩
    rw [Fin.val_zero, weight_zero]
    exact mul_pos h.2.1 (pow_pos (sub_pos.mpr hx1) N)

/-- T2, no interior zero: nonnegative coefficients of a nonzero polynomial on a nondegenerate
interval force positivity on the open interval. -/
theorem interior_pos {N : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hN : p.natDegree ≤ N)
    {low width : ℝ} (hw : 0 < width) (h : ∀ k, 0 ≤ restricted N p low width k) :
    ∀ u ∈ Set.Ioo low (low + width), 0 < p.eval u := by
  intro u hu
  set x := (u - low) / width
  have hux : u = low + width * x := by
    simp only [x]
    field_simp
    ring
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by linarith [hu.1]) hw
    · rw [div_lt_one hw]
      linarith [hu.2]
  rw [hux, restricted_value hN]
  have hterm (k : Fin (N + 1)) : 0 ≤ restricted N p low width k * weight N k x :=
    mul_nonneg (h k) (weight_pos N k hx).le
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hterm k) (Ne.symm ?_)
  intro hsum
  have hzero (k : Fin (N + 1)) : restricted N p low width k = 0 := by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm k)).mp hsum k (mem_univ _)
    exact (mul_eq_zero.mp hk).resolve_right (weight_pos N k hx).ne'
  apply hp
  apply Polynomial.funext
  intro z
  have hz : z = low + width * ((z - low) / width) := by
    field_simp
    ring
  rw [hz, restricted_value hN]
  simp [hzero]

/-- Contrapositive of T2: an interior root of a nonzero polynomial leaves a negative
coefficient on every enclosing interval, at every admissible formal degree. -/
theorem negative_of_interior_root {N : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hN : p.natDegree ≤ N)
    {low width r : ℝ} (hw : 0 < width) (hr : r ∈ Set.Ioo low (low + width))
    (hroot : p.eval r = 0) : ∃ k, restricted N p low width k < 0 := by
  by_contra hneg
  push Not at hneg
  exact (interior_pos hp hN hw hneg r hr).ne' hroot

/-- The convex hull bound alone: nonnegative coefficients give nonnegativity on the closed
interval. This is the weaker test that subdivision refutations F3 and F4 defeat. -/
theorem coefficients_nonneg {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {low width : ℝ}
    (h : ∀ k, 0 ≤ restricted N p low width k) :
    ∀ u ∈ Set.Icc low (low + width), 0 ≤ p.eval u := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := affine_coordinate low (low + width) u hu
  rw [add_sub_cancel_left, restricted_value hN]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h k) (weight_nonneg N k hx)

/-- The dyadic interval `[index / 2 ^ depth, (index + 1) / 2 ^ depth]`. -/
structure Leaf where
  depth : ℕ
  index : ℕ
deriving DecidableEq

def Leaf.low (l : Leaf) : ℝ := l.index / 2 ^ l.depth

def Leaf.width (l : Leaf) : ℝ := 1 / 2 ^ l.depth

def Leaf.high (l : Leaf) : ℝ := l.low + l.width

theorem Leaf.width_pos (l : Leaf) : 0 < l.width := by
  unfold Leaf.width
  positivity

theorem Leaf.high_eq (l : Leaf) : l.high = (l.index + 1) / 2 ^ l.depth := by
  unfold Leaf.high Leaf.low Leaf.width
  ring

/-- The checker test on a dyadic leaf. -/
def LeafPositive (N : ℕ) (p : ℝ[X]) (l : Leaf) : Prop := Passes N p l.low l.width

/-- Leaves laid end to end from `start` to `stop`, in order. -/
def Contiguous : ℝ → List Leaf → ℝ → Prop
  | start, [], stop => start = stop
  | start, l :: rest, stop => l.low = start ∧ Contiguous l.high rest stop

/-- The tiling condition a kernel checks: leaves in order, from `0` to `1`, no gaps. -/
def DyadicTiling (leaves : List Leaf) : Prop := Contiguous 0 leaves 1

theorem Contiguous.append {start middle stop : ℝ} {first second : List Leaf}
    (h1 : Contiguous start first middle) (h2 : Contiguous middle second stop) :
    Contiguous start (first ++ second) stop := by
  induction first generalizing start with
  | nil =>
    simp only [Contiguous] at h1
    subst h1
    exact h2
  | cons l rest ih => exact ⟨h1.1, ih h1.2⟩

theorem Contiguous.covers {start stop : ℝ} {leaves : List Leaf}
    (h : Contiguous start leaves stop) (hne : leaves ≠ []) :
    ∀ u ∈ Set.Icc start stop, ∃ l ∈ leaves, u ∈ Set.Icc l.low l.high := by
  induction leaves generalizing start with
  | nil => exact absurd rfl hne
  | cons l rest ih =>
    intro u hu
    by_cases hl : u ≤ l.high
    · exact ⟨l, List.mem_cons_self .., h.1 ▸ hu.1, hl⟩
    · cases rest with
      | nil =>
        have hs : l.high = stop := h.2
        exact absurd (hs ▸ hu.2) hl
      | cons l' rest' =>
        obtain ⟨m, hm, hum⟩ := ih h.2 (List.cons_ne_nil _ _) u ⟨(not_le.mp hl).le, hu.2⟩
        exact ⟨m, List.mem_cons_of_mem _ hm, hum⟩

theorem DyadicTiling.covers {leaves : List Leaf} (h : DyadicTiling leaves) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ l ∈ leaves, u ∈ Set.Icc l.low l.high := by
  apply Contiguous.covers h
  rintro rfl
  exact zero_ne_one (h : (0 : ℝ) = 1)

/-- The uniform tiling of depth `D`. -/
def uniform (D : ℕ) : List Leaf := (List.range (2 ^ D)).map (Leaf.mk D)

theorem contiguous_range (D start count : ℕ) :
    Contiguous ((start : ℝ) / 2 ^ D) ((List.range' start count).map (Leaf.mk D))
      (((start + count : ℕ) : ℝ) / 2 ^ D) := by
  induction count generalizing start with
  | zero => simp [Contiguous]
  | succ count ih =>
    refine ⟨rfl, ?_⟩
    have h := ih (start + 1)
    rw [Leaf.high_eq]
    push_cast at h ⊢
    rwa [show (start : ℝ) + 1 + count = start + (count + 1) by ring] at h

theorem uniform_tiling (D : ℕ) : DyadicTiling (uniform D) := by
  have h := contiguous_range D 0 (2 ^ D)
  simp only [CharP.cast_eq_zero, zero_div, zero_add, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [div_self (pow_ne_zero _ two_ne_zero)] at h
  simpa [DyadicTiling, uniform, List.range_eq_range'] using h

theorem mem_uniform {D : ℕ} {l : Leaf} : l ∈ uniform D ↔ l.depth = D ∧ l.index < 2 ^ D := by
  cases l
  simp only [uniform, List.mem_map, List.mem_range, Leaf.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨rfl, hi⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨_, hi, rfl, rfl⟩

theorem uniform_length (D : ℕ) : (uniform D).length = 2 ^ D := by
  simp [uniform]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.restricted_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.restricted_value

/-- info: 'Navier.Semantics.UnitSign.passes_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_pos

/-- info: 'Navier.Semantics.UnitSign.interior_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.interior_pos

/-- info: 'Navier.Semantics.UnitSign.negative_of_interior_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.negative_of_interior_root

/-- info: 'Navier.Semantics.UnitSign.coefficients_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.coefficients_nonneg

/-- info: 'Navier.Semantics.UnitSign.DyadicTiling.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DyadicTiling.covers

/-- info: 'Navier.Semantics.UnitSign.uniform_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.uniform_tiling
