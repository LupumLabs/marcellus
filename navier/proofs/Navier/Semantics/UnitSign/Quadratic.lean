import Navier.Semantics.UnitSign.Elevation
import Navier.Semantics.UnitSign.Normalization
import Navier.Semantics.UnitSign.Rounded.Model

/-! Exact theory of degree-two leaves. For `h = h0 + h1 X + h2 X^2` with integer coefficients,
`Δ = 4 h0 h2 - h1^2`, cell `(D, a)`, `s = 2^D`, the cleared coefficients at the formal degree
`2` (the native degree when `h2 ≠ 0`) are `c0 = s^2 h(a / s)`, `c2 = s^2 h((a + 1) / s)`
and `c1 = 2 s^2 b1`, the binomial multiples of the Bernstein coefficients of
`s^2 h((a + v) / s)` (`Quadratic.middle_eq`, `Quadratic.middle_eq_cleared`). With the vertex
offset `Y = h2 (2a + 1) + h1 s`:

`2 h2 c1 = Y^2 + Δ s^2 - h2^2`, `4 h2 c0 = (Y - h2)^2 + Δ s^2`, `4 h2 c2 = (Y + h2)^2 + Δ s^2`,
and `c0 - c1 + c2 = h2`.

A rejected cell of a quadratic positive on `[0, 1]` therefore has `h2 > 0`, `|Y| < h2` (the
vertex lies in the open cell), `Δ > 0` and `Δ 4^D < h2^2`; `Δ ≡ 0, 3 (mod 4)` gives `Δ ≥ 3`.
Offsets of one depth differ by multiples of `2 h2`, so at most one cell per depth is
rejected, and a rejected cell has a rejected parent. With fuel at least `τ`, where
`|h2| < 2^τ`, the greedy tiling is a path: depth `D ≤ τ` and exactly `D + 1` leaves. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

/-- A quadratic with nonpositive leading coefficient passes on every interval where it is
positive at both ends: `2 b1 = p(l) + p(l + w) - h2 w^2`. -/
theorem quadratic_passes_of_concave {p : ℝ[X]} (hp : p.natDegree ≤ 2) (h2 : p.coeff 2 ≤ 0)
    {low width : ℝ} (hl : 0 < p.eval low) (hr : 0 < p.eval (low + width)) :
    Passes 2 p low width := by
  refine passes_two hp hl ?_ hr
  have e0 := restricted_first hp low width
  have e2 := restricted_last hp low width
  have hmid : 2 * restricted 2 p low width 1 =
      p.eval low + p.eval (low + width) - p.coeff 2 * width ^ 2 := by
    rw [restricted_middle, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
      eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  nlinarith [sq_nonneg width]

namespace Quadratic

/-- `h0 + h1 X + h2 X^2` over `ℝ`. -/
def poly (h0 h1 h2 : ℤ) : ℝ[X] := C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2

/-- `Δ = 4 h0 h2 - h1^2`. -/
def disc (h0 h1 h2 : ℤ) : ℤ := 4 * h0 * h2 - h1 ^ 2

/-- `c0 = 4^D h(a / 2^D)`. -/
def first (h0 h1 h2 : ℤ) (D a : ℕ) : ℤ := h0 * 4 ^ D + h1 * 2 ^ D * a + h2 * a ^ 2

/-- `c2 = 4^D h((a + 1) / 2^D)`. -/
def last (h0 h1 h2 : ℤ) (D a : ℕ) : ℤ :=
  h0 * 4 ^ D + h1 * 2 ^ D * (a + 1) + h2 * ((a : ℤ) + 1) ^ 2

/-- `c1 = 2 · 4^D · b1`. -/
def middle (h0 h1 h2 : ℤ) (D a : ℕ) : ℤ :=
  2 * h0 * 4 ^ D + h1 * 2 ^ D * (2 * a + 1) + 2 * h2 * a * (a + 1)

/-- The vertex offset `Y = h2 (2a + 1) + h1 2^D`. -/
def offset (h1 h2 : ℤ) (D a : ℕ) : ℤ := h2 * (2 * a + 1) + h1 * 2 ^ D

theorem poly_natDegree (h0 h1 h2 : ℤ) : (poly h0 h1 h2).natDegree ≤ 2 := by
  unfold poly
  compute_degree

theorem poly_eval (h0 h1 h2 : ℤ) (x : ℝ) :
    (poly h0 h1 h2).eval x = h0 + h1 * x + h2 * x ^ 2 := by
  simp [poly]

theorem poly_coeff_two (h0 h1 h2 : ℤ) : (poly h0 h1 h2).coeff 2 = h2 := by
  simp only [poly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem four_pow (D : ℕ) : (4 : ℤ) ^ D = (2 ^ D) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem four_pow_real (D : ℕ) : (4 : ℝ) ^ D = (2 ^ D) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem first_eq (h0 h1 h2 : ℤ) (D a : ℕ) :
    (first h0 h1 h2 D a : ℝ) = 4 ^ D * (poly h0 h1 h2).eval ((a : ℝ) / 2 ^ D) := by
  simp only [first]
  push_cast
  rw [poly_eval]
  simp only [four_pow_real]
  field_simp

theorem last_eq (h0 h1 h2 : ℤ) (D a : ℕ) :
    (last h0 h1 h2 D a : ℝ) =
      4 ^ D * (poly h0 h1 h2).eval ((a : ℝ) / 2 ^ D + 1 / 2 ^ D) := by
  simp only [last]
  push_cast
  rw [poly_eval]
  simp only [four_pow_real]
  field_simp

/-- Normalization of `c1`: twice `4^D` times the middle Bernstein coefficient. -/
theorem middle_eq (h0 h1 h2 : ℤ) (D a : ℕ) :
    (middle h0 h1 h2 D a : ℝ) =
      2 * 4 ^ D * restricted 2 (poly h0 h1 h2) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) 1 := by
  rw [restricted_middle]
  simp only [poly, middle, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  push_cast
  simp only [four_pow_real]
  norm_num
  field_simp
  ring

theorem poly_map (h0 h1 h2 : ℤ) :
    (C h0 + C h1 * X + C h2 * X ^ 2 : ℤ[X]).map (Int.castRingHom ℝ) = poly h0 h1 h2 := by
  simp [poly]

theorem int_natDegree (h0 h1 h2 : ℤ) : (C h0 + C h1 * X + C h2 * X ^ 2 : ℤ[X]).natDegree ≤ 2 := by
  compute_degree

/-- `c1` is entry `1` of the cleared leaf vector of `Normalization` at degree `2`. -/
theorem middle_eq_cleared (h0 h1 h2 : ℤ) (D a : ℕ) :
    middle h0 h1 h2 D a = Normalization.cleared 2 D a (C h0 + C h1 * X + C h2 * X ^ 2) 1 := by
  have h := Normalization.cleared_eq (a := a) (D := D) (int_natDegree h0 h1 h2) 1
  rw [poly_map] at h
  simp only [Fin.val_one] at h
  have e : (middle h0 h1 h2 D a : ℝ) =
      Normalization.cleared 2 D a (C h0 + C h1 * X + C h2 * X ^ 2) 1 := by
    rw [h, middle_eq]
    simp only [Nat.choose_one_right, Nat.cast_ofNat]
    rw [four_pow_real, ← pow_mul, mul_comm D 2, pow_mul]
  exact_mod_cast e

/-- The cleared middle identity: `2 h2 c1 = Y^2 + Δ s^2 - h2^2`, `s = 2^D`. -/
theorem middle_identity (h0 h1 h2 : ℤ) (D a : ℕ) :
    2 * h2 * middle h0 h1 h2 D a = offset h1 h2 D a ^ 2 + disc h0 h1 h2 * 4 ^ D - h2 ^ 2 := by
  simp only [middle, offset, disc, four_pow]
  ring

theorem first_identity (h0 h1 h2 : ℤ) (D a : ℕ) :
    4 * h2 * first h0 h1 h2 D a = (offset h1 h2 D a - h2) ^ 2 + disc h0 h1 h2 * 4 ^ D := by
  simp only [first, offset, disc, four_pow]
  ring

theorem last_identity (h0 h1 h2 : ℤ) (D a : ℕ) :
    4 * h2 * last h0 h1 h2 D a = (offset h1 h2 D a + h2) ^ 2 + disc h0 h1 h2 * 4 ^ D := by
  simp only [last, offset, disc, four_pow]
  ring

/-- `c0 - c1 + c2 = h2`, the degree-two case of `Normalization.alternating_sum`. -/
theorem alternating (h0 h1 h2 : ℤ) (D a : ℕ) :
    first h0 h1 h2 D a - middle h0 h1 h2 D a + last h0 h1 h2 D a = h2 := by
  simp only [first, middle, last]
  ring

theorem disc_mod (h0 h1 h2 : ℤ) : disc h0 h1 h2 % 4 = 0 ∨ disc h0 h1 h2 % 4 = 3 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' h1
  · have e : disc h0 (2 * k) h2 = 4 * (h0 * h2 - k ^ 2) := by
      simp only [disc]
      ring
    rw [e]
    omega
  · have e : disc h0 (2 * k + 1) h2 = 4 * (h0 * h2 - k ^ 2 - k) - 1 := by
      simp only [disc]
      ring
    rw [e]
    omega

/-- `Δ > 0` forces `Δ ≥ 3`. -/
theorem disc_ge_three {h0 h1 h2 : ℤ} (h : 0 < disc h0 h1 h2) : 3 ≤ disc h0 h1 h2 := by
  rcases disc_mod h0 h1 h2 with e | e <;> omega

theorem cell_mem {D a : ℕ} (ha : a < 2 ^ D) :
    (0 : ℝ) ≤ (a : ℝ) / 2 ^ D ∧ (a : ℝ) / 2 ^ D + 1 / 2 ^ D ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ D := by positivity
  have ha' : (a : ℝ) + 1 ≤ 2 ^ D := by exact_mod_cast ha
  refine ⟨by positivity, ?_⟩
  rw [← add_div, div_le_one hp]
  exact ha'

/-- Positive cleared ends on a cell inside `[0, 1]`. -/
theorem ends_pos {h0 h1 h2 : ℤ} (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u)
    {D a : ℕ} (ha : a < 2 ^ D) : 0 < first h0 h1 h2 D a ∧ 0 < last h0 h1 h2 D a := by
  obtain ⟨h0', h1'⟩ := cell_mem ha
  have hw : (0 : ℝ) ≤ 1 / 2 ^ D := by positivity
  have e0 := hpos _ ⟨h0', by linarith⟩
  have e1 := hpos _ ⟨by linarith, h1'⟩
  have p0 : (0 : ℝ) < first h0 h1 h2 D a := by rw [first_eq]; positivity
  have p1 : (0 : ℝ) < last h0 h1 h2 D a := by rw [last_eq]; positivity
  exact ⟨by exact_mod_cast p0, by exact_mod_cast p1⟩

/-- The exact leaf test on a cell inside `[0, 1]` is the sign of `c1`. -/
theorem leafPositive_iff {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) {D a : ℕ} (ha : a < 2 ^ D) :
    LeafPositive 2 (poly h0 h1 h2) ⟨D, a⟩ ↔ 0 ≤ middle h0 h1 h2 D a := by
  show Passes 2 (poly h0 h1 h2) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) ↔ _
  have hq : (0 : ℝ) < 2 * 4 ^ D := by positivity
  have hm := middle_eq h0 h1 h2 D a
  obtain ⟨h0', h1'⟩ := cell_mem ha
  have hw : (0 : ℝ) ≤ 1 / 2 ^ D := by positivity
  constructor
  · intro h
    have := h.1 1
    have hr : (0 : ℝ) ≤ middle h0 h1 h2 D a := by rw [hm]; positivity
    exact_mod_cast hr
  · intro h
    refine passes_two (poly_natDegree h0 h1 h2) (hpos _ ⟨h0', by linarith⟩) ?_
      (hpos _ ⟨by linarith, h1'⟩)
    have hr : (0 : ℝ) ≤ middle h0 h1 h2 D a := by exact_mod_cast h
    rw [hm] at hr
    exact nonneg_of_mul_nonneg_right (by linarith) hq

/-- A cell is rejected when it lies in `[0, 1]` and fails the exact test. -/
def Rejected (h0 h1 h2 : ℤ) (D a : ℕ) : Prop :=
  a < 2 ^ D ∧ ¬ LeafPositive 2 (poly h0 h1 h2) ⟨D, a⟩

/-- A positive quadratic with `h2 ≤ 0` rejects no cell. -/
theorem not_rejected_of_concave {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) (h2n : h2 ≤ 0) (D a : ℕ) :
    ¬ Rejected h0 h1 h2 D a := by
  rintro ⟨ha, hrej⟩
  obtain ⟨h0', h1'⟩ := cell_mem ha
  have hw : (0 : ℝ) ≤ 1 / 2 ^ D := by positivity
  apply hrej
  show Passes 2 (poly h0 h1 h2) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D)
  refine quadratic_passes_of_concave (poly_natDegree h0 h1 h2) ?_ (hpos _ ⟨h0', by linarith⟩)
    (hpos _ ⟨by linarith, h1'⟩)
  rw [poly_coeff_two]
  exact_mod_cast h2n

/-- Rejected cells of a positive quadratic: the vertex lies in the open cell, `Δ > 0` and
`Δ 4^D < h2^2`. -/
theorem rejected_bounds {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) {D a : ℕ}
    (hrej : Rejected h0 h1 h2 D a) :
    0 < h2 ∧ |offset h1 h2 D a| < h2 ∧ 0 < disc h0 h1 h2 ∧ disc h0 h1 h2 * 4 ^ D < h2 ^ 2 := by
  have h2p : 0 < h2 := by
    by_contra hn
    exact not_rejected_of_concave hpos (not_lt.mp hn) D a hrej
  obtain ⟨ha, hn⟩ := hrej
  have hc1 : middle h0 h1 h2 D a < 0 := by
    by_contra hc
    exact hn ((leafPositive_iff hpos ha).mpr (not_lt.mp hc))
  obtain ⟨hc0, hc2⟩ := ends_pos hpos ha
  have hm := middle_identity h0 h1 h2 D a
  have hf := first_identity h0 h1 h2 D a
  have hl := last_identity h0 h1 h2 D a
  set Y := offset h1 h2 D a
  set Δ := disc h0 h1 h2
  set q : ℤ := 4 ^ D
  have hq : 0 < q := by positivity
  have hneg : Y ^ 2 + Δ * q < h2 ^ 2 := by nlinarith
  have hY : |Y| < h2 := by
    rw [abs_lt]
    constructor
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  -- the vertex `-h1 / (2 h2)` lies in the cell, where `p = Δ / (4 h2)`
  have hΔ : 0 < Δ := by
    obtain ⟨hy1, hy2⟩ := abs_lt.mp hY
    have hs : (0 : ℝ) < 2 ^ D := by positivity
    have h2r : (0 : ℝ) < h2 := by exact_mod_cast h2p
    have hYr : (Y : ℝ) = h2 * (2 * a + 1) + h1 * 2 ^ D := by simp [Y, offset]
    obtain ⟨m0, m1⟩ := cell_mem ha
    set x : ℝ := -(h1 : ℝ) / (2 * h2)
    have hx0 : (a : ℝ) / 2 ^ D ≤ x := by
      rw [div_le_div_iff₀ hs (by positivity)]
      have : (Y : ℝ) < h2 := by exact_mod_cast hy2
      nlinarith
    have hx1 : x ≤ (a : ℝ) / 2 ^ D + 1 / 2 ^ D := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hs]
      have : (-h2 : ℝ) < Y := by exact_mod_cast hy1
      nlinarith
    have hv := hpos x ⟨m0.trans hx0, hx1.trans m1⟩
    rw [poly_eval] at hv
    have e : (h0 : ℝ) + h1 * x + h2 * x ^ 2 = Δ / (4 * h2) := by
      simp only [x, Δ, disc]
      push_cast
      field_simp
      ring
    rw [e] at hv
    have : (0 : ℝ) < Δ := by
      have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * h2)).mp hv
      exact this
    exact_mod_cast this
  exact ⟨h2p, hY, hΔ, by nlinarith⟩

/-- At most one rejected cell per depth. -/
theorem rejected_unique {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) {D a b : ℕ}
    (ha : Rejected h0 h1 h2 D a) (hb : Rejected h0 h1 h2 D b) : a = b := by
  obtain ⟨h2p, hYa, -, -⟩ := rejected_bounds hpos ha
  obtain ⟨-, hYb, -, -⟩ := rejected_bounds hpos hb
  have e : offset h1 h2 D b - offset h1 h2 D a = 2 * h2 * ((b : ℤ) - a) := by
    simp only [offset]
    ring
  obtain ⟨a1, a2⟩ := abs_lt.mp hYa
  obtain ⟨b1, b2⟩ := abs_lt.mp hYb
  rcases lt_trichotomy (a : ℤ) b with h | h | h
  · nlinarith
  · exact_mod_cast h
  · nlinarith

/-- The rejected cells form a chain: the parent of a rejected cell is rejected. -/
theorem rejected_parent {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) {D a : ℕ}
    (hrej : Rejected h0 h1 h2 (D + 1) a) : Rejected h0 h1 h2 D (a / 2) := by
  obtain ⟨h2p, hY, hΔ, hq⟩ := rejected_bounds hpos hrej
  have ha : a / 2 < 2 ^ D := by have := hrej.1; rw [pow_succ] at this; omega
  refine ⟨ha, fun hp => ?_⟩
  have hc := (leafPositive_iff hpos ha).mp hp
  have hm := middle_identity h0 h1 h2 D (a / 2)
  set Yp := offset h1 h2 D (a / 2)
  have hYc : offset h1 h2 (D + 1) a = 2 * Yp - h2 ∨ offset h1 h2 (D + 1) a = 2 * Yp + h2 := by
    rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
    · left
      simp only [Yp, offset, show 2 * m / 2 = m by omega, pow_succ]
      push_cast
      ring
    · right
      simp only [Yp, offset, show (2 * m + 1) / 2 = m by omega, pow_succ]
      push_cast
      ring
  have e4 : (4 : ℤ) ^ (D + 1) = 4 * 4 ^ D := by ring
  rw [e4] at hq
  have hq0 : (0 : ℤ) < 4 ^ D := by positivity
  have hΔq : 0 < disc h0 h1 h2 * 4 ^ D := mul_pos hΔ hq0
  -- the child bound gives `Yp^2 + Δ 4^D < ± Yp h2`, hence `|Yp| < h2` and `c1 < 0`
  have hchild : offset h1 h2 (D + 1) a ^ 2 + disc h0 h1 h2 * (4 * 4 ^ D) < h2 ^ 2 := by
    have := middle_identity h0 h1 h2 (D + 1) a
    have hc1 : middle h0 h1 h2 (D + 1) a < 0 := by
      by_contra hc
      exact hrej.2 ((leafPositive_iff hpos hrej.1).mpr (not_lt.mp hc))
    rw [e4] at this
    nlinarith
  have hpar : Yp ^ 2 + disc h0 h1 h2 * 4 ^ D < h2 ^ 2 := by
    rcases hYc with e | e <;> rw [e] at hchild
    · have h1 : Yp ^ 2 + disc h0 h1 h2 * 4 ^ D < Yp * h2 := by nlinarith
      nlinarith
    · have h1 : Yp ^ 2 + disc h0 h1 h2 * 4 ^ D < -(Yp * h2) := by nlinarith
      nlinarith
  nlinarith

/-- Rejected depths stay below `τ` when `|h2| < 2^τ`. -/
theorem rejected_depth {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (poly h0 h1 h2).eval u) {τ : ℕ} (hτ : |h2| < 2 ^ τ)
    {D a : ℕ} (hrej : Rejected h0 h1 h2 D a) : D < τ := by
  obtain ⟨h2p, -, hΔ, hq⟩ := rejected_bounds hpos hrej
  have h3 := disc_ge_three hΔ
  rw [abs_of_pos h2p] at hτ
  have hsq : h2 ^ 2 < (4 : ℤ) ^ τ := by
    rw [four_pow]
    exact pow_lt_pow_left₀ hτ h2p.le (by norm_num)
  have hq0 : (0 : ℤ) < 4 ^ D := by positivity
  have : (4 : ℤ) ^ D < 4 ^ τ := by nlinarith
  by_contra hD
  have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 4) (not_lt.mp hD)
  omega

/-! Greedy tilings. -/

open Classical in
/-- Greedy bisection: keep a passing cell, split a failing one, at most `fuel` levels down. -/
def greedy (N : ℕ) (p : ℝ[X]) : ℕ → ℕ → ℕ → List Leaf
  | 0, D, a => [⟨D, a⟩]
  | fuel + 1, D, a =>
    if LeafPositive N p ⟨D, a⟩ then [⟨D, a⟩]
    else greedy N p fuel (D + 1) (2 * a) ++ greedy N p fuel (D + 1) (2 * a + 1)

theorem greedy_of_pass {N : ℕ} {p : ℝ[X]} {D a : ℕ} (h : LeafPositive N p ⟨D, a⟩) :
    ∀ fuel, greedy N p fuel D a = [⟨D, a⟩]
  | 0 => rfl
  | _ + 1 => by simp [greedy, h]

theorem greedy_contiguous (N : ℕ) (p : ℝ[X]) : ∀ (fuel D a : ℕ),
    Contiguous (Leaf.low ⟨D, a⟩) (greedy N p fuel D a) (Leaf.high ⟨D, a⟩)
  | 0, D, a => ⟨rfl, rfl⟩
  | fuel + 1, D, a => by
    simp only [greedy]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · have c1 := greedy_contiguous N p fuel (D + 1) (2 * a)
      have c2 := greedy_contiguous N p fuel (D + 1) (2 * a + 1)
      have e1 : Leaf.low ⟨D + 1, 2 * a⟩ = Leaf.low ⟨D, a⟩ := Rounded.low_even D a
      have e2 : Leaf.high ⟨D + 1, 2 * a⟩ = Leaf.low ⟨D + 1, 2 * a + 1⟩ := by
        simp only [Leaf.high, Leaf.low, Leaf.width]
        rw [Rounded.low_even, Rounded.low_odd, Rounded.width_succ]
      have e3 : Leaf.high ⟨D + 1, 2 * a + 1⟩ = Leaf.high ⟨D, a⟩ := by
        simp only [Leaf.high, Leaf.low, Leaf.width]
        rw [Rounded.low_odd, Rounded.width_succ]
        ring
      rw [e1, e2] at c1
      rw [e3] at c2
      exact c1.append c2

theorem greedy_tiling (N : ℕ) (p : ℝ[X]) (fuel : ℕ) : DyadicTiling (greedy N p fuel 0 0) := by
  simpa [DyadicTiling, Leaf.low, Leaf.high, Leaf.width] using greedy_contiguous N p fuel 0 0

theorem greedy_index (N : ℕ) (p : ℝ[X]) : ∀ (fuel D a : ℕ), a < 2 ^ D →
    ∀ l ∈ greedy N p fuel D a, l.index < 2 ^ l.depth
  | 0, D, a, ha, l, hl => by
    simp only [greedy, List.mem_singleton] at hl
    subst hl
    exact ha
  | fuel + 1, D, a, ha, l, hl => by
    simp only [greedy] at hl
    split_ifs at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact ha
    · have h1 : 2 * a < 2 ^ (D + 1) := by rw [pow_succ]; omega
      have h2 : 2 * a + 1 < 2 ^ (D + 1) := by rw [pow_succ]; omega
      rcases List.mem_append.mp hl with hl | hl
      · exact greedy_index N p fuel (D + 1) (2 * a) h1 l hl
      · exact greedy_index N p fuel (D + 1) (2 * a + 1) h2 l hl

theorem greedy_pass_or_deep (N : ℕ) (p : ℝ[X]) : ∀ (fuel D a : ℕ),
    ∀ l ∈ greedy N p fuel D a, LeafPositive N p l ∨ l.depth = D + fuel
  | 0, D, a, l, hl => by
    simp only [greedy, List.mem_singleton] at hl
    subst hl
    exact Or.inr rfl
  | fuel + 1, D, a, l, hl => by
    simp only [greedy] at hl
    split_ifs at hl with hp
    · simp only [List.mem_singleton] at hl
      subst hl
      exact Or.inl hp
    · rcases List.mem_append.mp hl with hl | hl
      · rcases greedy_pass_or_deep N p fuel (D + 1) (2 * a) l hl with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rcases greedy_pass_or_deep N p fuel (D + 1) (2 * a + 1) l hl with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)

/-- If every cell inside `[0, 1]` at depth at least `τ` passes, greedy leaves below a cell
inside `[0, 1]` have depth at most `max D τ`. -/
theorem greedy_depth (N : ℕ) (p : ℝ[X]) {τ : ℕ}
    (hdeep : ∀ D a, a < 2 ^ D → τ ≤ D → LeafPositive N p ⟨D, a⟩) :
    ∀ (fuel D a : ℕ), a < 2 ^ D → ∀ l ∈ greedy N p fuel D a, l.depth ≤ max D τ
  | 0, D, a, _, l, hl => by
    simp only [greedy, List.mem_singleton] at hl
    subst hl
    exact le_max_left _ _
  | fuel + 1, D, a, ha, l, hl => by
    simp only [greedy] at hl
    split_ifs at hl with hp
    · simp only [List.mem_singleton] at hl
      subst hl
      exact le_max_left _ _
    · have hD : D < τ := by
        by_contra h
        exact hp (hdeep D a ha (not_lt.mp h))
      have h1 : 2 * a < 2 ^ (D + 1) := by rw [pow_succ]; omega
      have h2 : 2 * a + 1 < 2 ^ (D + 1) := by rw [pow_succ]; omega
      rcases List.mem_append.mp hl with hl | hl
      · have := greedy_depth N p hdeep fuel (D + 1) (2 * a) h1 l hl
        omega
      · have := greedy_depth N p hdeep fuel (D + 1) (2 * a + 1) h2 l hl
        omega

/-- If at most one cell per depth fails, the greedy tiling below a cell is a path: `k + 1`
leaves, maximal depth `D + k`. -/
theorem greedy_path (N : ℕ) (p : ℝ[X])
    (huniq : ∀ D a b, a < 2 ^ D → b < 2 ^ D → ¬ LeafPositive N p ⟨D, a⟩ →
      ¬ LeafPositive N p ⟨D, b⟩ → a = b) :
    ∀ (fuel D a : ℕ), a < 2 ^ D → ∃ k, (greedy N p fuel D a).length = k + 1 ∧
      (∀ l ∈ greedy N p fuel D a, l.depth ≤ D + k) ∧ ∃ l ∈ greedy N p fuel D a, l.depth = D + k
  | 0, D, a, _ => ⟨0, rfl, by simp [greedy], by simp [greedy]⟩
  | fuel + 1, D, a, ha => by
    by_cases hp : LeafPositive N p ⟨D, a⟩
    · rw [greedy_of_pass hp]
      exact ⟨0, rfl, by simp, by simp⟩
    · simp only [greedy, hp, if_false]
      have h1 : 2 * a < 2 ^ (D + 1) := by rw [pow_succ]; omega
      have h2 : 2 * a + 1 < 2 ^ (D + 1) := by rw [pow_succ]; omega
      have hone : LeafPositive N p ⟨D + 1, 2 * a⟩ ∨ LeafPositive N p ⟨D + 1, 2 * a + 1⟩ := by
        by_contra hc
        push Not at hc
        have := huniq (D + 1) _ _ h1 h2 hc.1 hc.2
        omega
      rcases hone with hl | hr
      · obtain ⟨k, hk, hd, hx⟩ := greedy_path N p huniq fuel (D + 1) (2 * a + 1) h2
        rw [greedy_of_pass hl]
        refine ⟨k + 1, by simp [hk], fun l hl' => ?_, ?_⟩
        · rcases List.mem_append.mp hl' with hl' | hl'
          · simp only [List.mem_singleton] at hl'
            subst hl'
            show D + 1 ≤ D + (k + 1)
            omega
          · have := hd l hl'
            omega
        · obtain ⟨l, hl', hld⟩ := hx
          exact ⟨l, List.mem_append_right _ hl', by omega⟩
      · obtain ⟨k, hk, hd, hx⟩ := greedy_path N p huniq fuel (D + 1) (2 * a) h1
        rw [greedy_of_pass hr]
        refine ⟨k + 1, by simp [hk], fun l hl' => ?_, ?_⟩
        · rcases List.mem_append.mp hl' with hl' | hl'
          · have := hd l hl'
            omega
          · simp only [List.mem_singleton] at hl'
            subst hl'
            show D + 1 ≤ D + (k + 1)
            omega
        · obtain ⟨l, hl', hld⟩ := hx
          exact ⟨l, List.mem_append_left _ hl', by omega⟩

end Quadratic

/-- Cleared middle identity of a degree-two leaf: `2 h2 c1 = Y^2 + Δ 4^D - h2^2` with
`c1 = 2 · 4^D · b1`, `Y = h2 (2a + 1) + h1 2^D`, `Δ = 4 h0 h2 - h1^2`. -/
theorem quadratic_middle_identity (h0 h1 h2 : ℤ) (D a : ℕ) :
    (Quadratic.middle h0 h1 h2 D a : ℝ) =
        2 * 4 ^ D * restricted 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2)
          ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) 1 ∧
      2 * h2 * Quadratic.middle h0 h1 h2 D a =
        (h2 * (2 * a + 1) + h1 * 2 ^ D) ^ 2 + (4 * h0 * h2 - h1 ^ 2) * 4 ^ D - h2 ^ 2 :=
  ⟨Quadratic.middle_eq h0 h1 h2 D a, Quadratic.middle_identity h0 h1 h2 D a⟩

/-- `Δ ≡ 0, 3 (mod 4)`; in particular `Δ > 0` forces `Δ ≥ 3`. -/
theorem quadratic_disc (h0 h1 h2 : ℤ) :
    ((4 * h0 * h2 - h1 ^ 2) % 4 = 0 ∨ (4 * h0 * h2 - h1 ^ 2) % 4 = 3) ∧
      (0 < 4 * h0 * h2 - h1 ^ 2 → 3 ≤ 4 * h0 * h2 - h1 ^ 2) :=
  ⟨Quadratic.disc_mod h0 h1 h2, Quadratic.disc_ge_three⟩

/-- Rejected cells of a quadratic positive on `[0, 1]`: `h2 > 0`, the offset bound, `Δ > 0`
and `Δ 4^D < h2^2`; at most one rejected cell per depth, and the parent of a rejected cell is
rejected. -/
theorem quadratic_rejected {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2).eval u) {D a : ℕ}
    (ha : a < 2 ^ D)
    (hrej : ¬ LeafPositive 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) ⟨D, a⟩) :
    0 < h2 ∧ |h2 * (2 * a + 1) + h1 * 2 ^ D| < h2 ∧ 0 < 4 * h0 * h2 - h1 ^ 2 ∧
      (4 * h0 * h2 - h1 ^ 2) * 4 ^ D < h2 ^ 2 ∧
      (∀ b < 2 ^ D, ¬ LeafPositive 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) ⟨D, b⟩ →
        b = a) ∧
      ∀ D', D = D' + 1 →
        ¬ LeafPositive 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) ⟨D', a / 2⟩ :=
  ⟨(Quadratic.rejected_bounds hpos ⟨ha, hrej⟩).1, (Quadratic.rejected_bounds hpos ⟨ha, hrej⟩).2.1,
    (Quadratic.rejected_bounds hpos ⟨ha, hrej⟩).2.2.1,
    (Quadratic.rejected_bounds hpos ⟨ha, hrej⟩).2.2.2,
    fun b hb hbr => Quadratic.rejected_unique hpos ⟨hb, hbr⟩ ⟨ha, hrej⟩,
    fun D' hD => by subst hD; exact (Quadratic.rejected_parent hpos ⟨ha, hrej⟩).2⟩

/-- The greedy tiling of a quadratic positive on `[0, 1]` with `|h2| < 2^τ`, for any fuel
`≥ τ`: a passing dyadic tiling of some depth `D ≤ τ` with exactly `D + 1` leaves. Covers
`h2 ≤ 0`, where `[0, 1]` itself passes (`D = 0`). -/
theorem quadratic_greedy {h0 h1 h2 : ℤ}
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2).eval u)
    {τ : ℕ} (hτ : |h2| < 2 ^ τ) {fuel : ℕ} (hfuel : τ ≤ fuel) :
    DyadicTiling (Quadratic.greedy 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) fuel 0 0) ∧
      (∀ l ∈ Quadratic.greedy 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) fuel 0 0,
        LeafPositive 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) l) ∧
      ∃ D ≤ τ,
        (∀ l ∈ Quadratic.greedy 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) fuel 0 0,
          l.depth ≤ D) ∧
        (∃ l ∈ Quadratic.greedy 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) fuel 0 0,
          l.depth = D) ∧
        (Quadratic.greedy 2 (C (h0 : ℝ) + C (h1 : ℝ) * X + C (h2 : ℝ) * X ^ 2) fuel 0 0).length =
          D + 1 := by
  change ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (Quadratic.poly h0 h1 h2).eval u at hpos
  change DyadicTiling (Quadratic.greedy 2 (Quadratic.poly h0 h1 h2) fuel 0 0) ∧
    (∀ l ∈ Quadratic.greedy 2 (Quadratic.poly h0 h1 h2) fuel 0 0,
      LeafPositive 2 (Quadratic.poly h0 h1 h2) l) ∧ ∃ D ≤ τ,
      (∀ l ∈ Quadratic.greedy 2 (Quadratic.poly h0 h1 h2) fuel 0 0, l.depth ≤ D) ∧
      (∃ l ∈ Quadratic.greedy 2 (Quadratic.poly h0 h1 h2) fuel 0 0, l.depth = D) ∧
      (Quadratic.greedy 2 (Quadratic.poly h0 h1 h2) fuel 0 0).length = D + 1
  have hdeep : ∀ D a, a < 2 ^ D → τ ≤ D → LeafPositive 2 (Quadratic.poly h0 h1 h2) ⟨D, a⟩ := by
    intro D a ha hD
    by_contra hn
    have := Quadratic.rejected_depth hpos hτ ⟨ha, hn⟩
    omega
  have huniq : ∀ D a b, a < 2 ^ D → b < 2 ^ D → ¬ LeafPositive 2 (Quadratic.poly h0 h1 h2) ⟨D, a⟩ →
      ¬ LeafPositive 2 (Quadratic.poly h0 h1 h2) ⟨D, b⟩ → a = b :=
    fun D a b ha hb hna hnb => Quadratic.rejected_unique hpos ⟨ha, hna⟩ ⟨hb, hnb⟩
  obtain ⟨k, hk, hd, hx⟩ := Quadratic.greedy_path 2 _ huniq fuel 0 0 (by norm_num)
  have hdepth := Quadratic.greedy_depth 2 _ hdeep fuel 0 0 (by norm_num)
  refine ⟨Quadratic.greedy_tiling 2 _ fuel, fun l hl => ?_, k, ?_, fun l hl => by
    have := hd l hl; omega, by simpa using hx, hk⟩
  · rcases Quadratic.greedy_pass_or_deep 2 _ fuel 0 0 l hl with h | h
    · exact h
    · exact hdeep _ _ (Quadratic.greedy_index 2 _ fuel 0 0 (by norm_num) l hl) (by omega)
  · obtain ⟨l, hl, hld⟩ := hx
    have := hdepth l hl
    omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.quadratic_passes_of_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quadratic_passes_of_concave

/-- info: 'Navier.Semantics.UnitSign.quadratic_middle_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quadratic_middle_identity

/-- info: 'Navier.Semantics.UnitSign.quadratic_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quadratic_disc

/-- info: 'Navier.Semantics.UnitSign.quadratic_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quadratic_rejected

/-- info: 'Navier.Semantics.UnitSign.quadratic_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.quadratic_greedy
