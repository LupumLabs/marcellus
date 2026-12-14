import Navier.Semantics.UnitSign.LowerFamilies.HeightOne
import Navier.Semantics.UnitSign.Greedy

/-! The rational wells family.

`n = d / 2 ≥ 2`, `b = 4n + 1`, odd `A ≥ 8b`, `Q = (A X - 1) ∏_{1 ≤ j < n} (b X - (n + j))`,
`P = Q^2 + X^d` (`wellsQ`, `wellsP` over `ℝ`; `wellsQZ`, `wellsPZ` over `ℤ`). Anchors
`x_0 = 1/A`, `x_j = (n + j) / b`: simple roots of `Q`, non-dyadic, at least `1 / b` apart
(`anchor_sep`), with `P(x) = x^d` and `P''(x) ≥ 2 Q'(x)^2`. `|Q'(x_0)| ≥ A`, `|Q'(x_j)| ≥ b A / 8`.
By the depth bound, a cell of depth `D` holding `x_0` with coefficients `≥ 0` at a degree `R ≥ d` has
`2 A^d ≤ R (R - 1) 4^D` (`wells_cell_zero`); one holding `x_j`, with `x_j < 1/2`, has
`A^2 2^d ≤ 32 R (R - 1) 4^D` (`wells_cell_well`). Below the common depth `C` with `2b ≤ 2^C`,
a cell holds at most one anchor,
so the rejected cells along the anchors are distinct: for depths `E₀`, `E₁` at which the two laws
fail, `wells_leaves` counts `1 + (E₀ + 1 - C) + (n - 1)(E₁ + 1 - C)` leaves, at formal degrees
chosen per leaf in `[d, R]`.

Height: `|P_i| ≤ 1 + (A + 1)^2 (2b)^(2(n - 1))` by coefficientwise domination with
`(A X + 1) ∏ (b X + (n + j))` (`wellsPZ_height`); degree exactly `d` (`wellsPZ_natDegree`);
positive on `[0, 1]` (`wellsPZ_pos`). For `A = 2^s + 1` the height is at most `2^τ`,
`τ = 2s + 3 + 2C(n - 1)` (`wells_height_pow`), and `wells_explicit` gives at least
`1 + (⌊s d / 2⌋ - γ + 1 - C) + (n - 1)(s - γ - 2 - C)` leaves for formal degrees `≤ 2^γ`, which
grows like `(d/2 + n - 1) τ / 2` as `s → ∞` with `d`, `C` and `γ` fixed. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Curvature

set_option autoImplicit false

noncomputable section

namespace LowerFamilies

/-- The product of the rational well factors `b X - (n + j)`, `1 ≤ j < n`, `b = 4n + 1`. -/
def wellsW (n : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.Ico 1 n, (C ((4 * n + 1 : ℕ) : ℝ) * X - C ((n + j : ℕ) : ℝ))

/-- `Q = (A X - 1) W`. -/
def wellsQ (n A : ℕ) : ℝ[X] := (C (A : ℝ) * X - 1) * wellsW n

/-- `P = Q^2 + X^d`, `n = d / 2`. -/
def wellsP (d A : ℕ) : ℝ[X] := wellsQ (d / 2) A ^ 2 + X ^ d

theorem wellsW_eval (n : ℕ) (x : ℝ) :
    (wellsW n).eval x = ∏ j ∈ Finset.Ico 1 n, ((4 * n + 1 : ℕ) * x - (n + j : ℕ)) := by
  simp [wellsW, eval_prod]

theorem wellsQ_eval (n A : ℕ) (x : ℝ) :
    (wellsQ n A).eval x = (A * x - 1) * (wellsW n).eval x := by
  simp [wellsQ]

/-- The anchors: `1/A` at index `0`, `(n + j) / b` at index `j ≥ 1`. -/
def anchor (n A j : ℕ) : ℝ := if j = 0 then 1 / A else (n + j : ℕ) / (4 * n + 1 : ℕ)

theorem anchor_zero (n A : ℕ) : anchor n A 0 = 1 / A := by simp [anchor]

theorem anchor_pos {n A j : ℕ} (hj : j ≠ 0) :
    anchor n A j = (n + j : ℕ) / (4 * n + 1 : ℕ) := by simp [anchor, hj]

theorem wellsW_root {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    (wellsW n).eval (((n + j : ℕ) : ℝ) / (4 * n + 1 : ℕ)) = 0 := by
  rw [wellsW_eval]
  refine Finset.prod_eq_zero hj ?_
  have hb : ((4 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem wellsQ_root (n : ℕ) {A : ℕ} (hA : 0 < A) {j : ℕ} (hj : j = 0 ∨ j ∈ Finset.Ico 1 n) :
    (wellsQ n A).eval (anchor n A j) = 0 := by
  rw [wellsQ_eval]
  rcases hj with rfl | hj
  · rw [anchor_zero]
    have : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    field_simp
    ring
  · rw [anchor_pos (by have := (Finset.mem_Ico.mp hj).1; omega), wellsW_root hj, mul_zero]

/-- `Q'` at `1/A` is `A W(1/A)`, and `|W(1/A)| ≥ 1` once `A ≥ 8 b`. -/
theorem wellsQ_deriv_zero {n A : ℕ} (hA : 8 * (4 * n + 1) ≤ A) :
    (A : ℝ) ≤ |(derivative (wellsQ n A)).eval (1 / (A : ℝ))| := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hd : (derivative (wellsQ n A)).eval (1 / (A : ℝ)) =
      A * (wellsW n).eval (1 / (A : ℝ)) := by
    simp only [wellsQ, derivative_mul, derivative_sub, derivative_X, derivative_C,
      derivative_one, sub_zero, zero_mul, zero_add, mul_one, eval_add, eval_mul, eval_C,
      eval_sub, eval_X, eval_one]
    field_simp
    ring
  rw [hd, abs_mul, abs_of_pos hA0]
  refine le_mul_of_one_le_right hA0.le ?_
  rw [wellsW_eval, Finset.abs_prod]
  calc
    (1 : ℝ) = ∏ j ∈ Finset.Ico 1 n, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun j hj => ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hbA : ((4 * n + 1 : ℕ) : ℝ) * (1 / A) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_div_iff₀ hA0 (by norm_num)]
        have : ((8 * (4 * n + 1) : ℕ) : ℝ) ≤ A := by exact_mod_cast hA
        push_cast at this ⊢
        linarith
      have hnj : (2 : ℝ) ≤ ((n + j : ℕ) : ℝ) := by
        have : 1 ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
        exact_mod_cast (by omega : 2 ≤ n + j)
      have hpos : (0 : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) * (1 / A) := by positivity
      rw [abs_of_neg (by linarith)]
      linarith

/-- `W'` at the well `x_j = (n + j) / b` is `b ∏_{k ≠ j} (j - k)`, of absolute value `≥ b`. -/
theorem wellsW_deriv {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    ((4 * n + 1 : ℕ) : ℝ) ≤
      |(derivative (wellsW n)).eval (((n + j : ℕ) : ℝ) / (4 * n + 1 : ℕ))| := by
  classical
  set b : ℝ := ((4 * n + 1 : ℕ) : ℝ)
  have hb : 0 < b := by positivity
  set x : ℝ := ((n + j : ℕ) : ℝ) / b
  have hbx : b * x = ((n + j : ℕ) : ℝ) := by simp only [x]; field_simp
  rw [wellsW, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single j]
  · simp only [derivative_sub, derivative_C_mul_X, derivative_C, sub_zero, eval_mul, eval_C,
      eval_prod, eval_sub, eval_X]
    rw [abs_mul, Finset.abs_prod, abs_of_pos hb]
    refine le_mul_of_one_le_left hb.le ?_
    calc
      (1 : ℝ) = ∏ k ∈ (Finset.Ico 1 n).erase j, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun k hk => ?_
        have hkj := Finset.ne_of_mem_erase hk
        rw [hbx]
        push_cast
        have : (j : ℝ) ≠ k := by exact_mod_cast hkj.symm
        rcases lt_or_gt_of_ne hkj with h | h
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
        · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]
          linarith
  · intro k hk hkj
    rw [eval_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hkj, hj⟩) ?_
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    rw [hbx, sub_self]
  · intro hj'
    exact absurd hj hj'

/-- `|Q'(x_j)| ≥ b A / 8` at a rational well, for `A ≥ 8`. -/
theorem wellsQ_deriv_well {n A j : ℕ} (hA : 8 ≤ A) (hj : j ∈ Finset.Ico 1 n) :
    ((4 * n + 1 : ℕ) : ℝ) * A / 8 ≤
      |(derivative (wellsQ n A)).eval (((n + j : ℕ) : ℝ) / (4 * n + 1 : ℕ))| := by
  set b : ℝ := ((4 * n + 1 : ℕ) : ℝ)
  have hb : 0 < b := by positivity
  set x : ℝ := ((n + j : ℕ) : ℝ) / b
  have hA' : (8 : ℝ) ≤ A := by exact_mod_cast hA
  have hd : (derivative (wellsQ n A)).eval x = (A * x - 1) * (derivative (wellsW n)).eval x := by
    simp only [wellsQ, derivative_mul, derivative_sub, derivative_X, derivative_C,
      derivative_one, sub_zero, zero_mul, zero_add, mul_one, eval_add, eval_mul, eval_C,
      eval_sub, eval_X, eval_one]
    rw [wellsW_root hj]
    ring
  have hx4 : 1 / 4 ≤ x := by
    simp only [x, b]
    rw [div_le_div_iff₀ (by norm_num) hb]
    have h1 := (Finset.mem_Ico.mp hj).1
    have : ((4 * n + 1 : ℕ) : ℝ) ≤ 4 * ((n + j : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hAx : (A : ℝ) / 8 ≤ A * x - 1 := by nlinarith
  rw [hd, abs_mul, abs_of_pos (by linarith)]
  have hW := wellsW_deriv hj
  calc
    b * A / 8 = (A / 8) * b := by ring
    _ ≤ (A * x - 1) * |(derivative (wellsW n)).eval x| :=
      mul_le_mul hAx hW hb.le (by linarith)

/-- `P(a) = a^d` and `P''(a) ≥ 2 Q'(a)^2` at a root `a ≥ 0` of `Q`. -/
theorem wellsP_at_root {d A : ℕ} {a : ℝ} (ha : 0 ≤ a) (hq : (wellsQ (d / 2) A).eval a = 0) :
    (wellsP d A).eval a = a ^ d ∧
      2 * (derivative (wellsQ (d / 2) A)).eval a ^ 2 ≤
        (derivative (derivative (wellsP d A))).eval a := by
  refine ⟨by simp [wellsP, hq], ?_⟩
  have hX := second_X_pow_nonneg d ha
  have e : wellsP d A = 1 * wellsQ (d / 2) A ^ 2 + X ^ d := by rw [wellsP, one_mul]
  rw [e, derivative_add, derivative_add, eval_add, second_mul_sq]
  simp only [eval_add, eval_mul, eval_ofNat, eval_pow, hq, zero_mul, add_zero,
    derivative_one, derivative_zero, eval_zero, mul_one]
  linarith

/-- Per cell, the anchor `1/A`: a cell of depth `D` holding it with coefficients `≥ 0` at a degree
`R ≥ natDegree P` has `2 A^d ≤ R (R - 1) 4^D`. -/
theorem wells_cell_zero {d A R : ℕ} (hA : 8 * (4 * (d / 2) + 1) ≤ A) (hodd : Odd A)
    (hR : (wellsP d A).natDegree ≤ R) {l : Leaf}
    (h : ∀ k, 0 ≤ restricted R (wellsP d A) l.low l.width k)
    (hx : 1 / (A : ℝ) ∈ Set.Icc l.low l.high) :
    2 * (A : ℝ) ^ d ≤ R * (R - 1) * 4 ^ l.depth := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hndvd : ¬ A ∣ 1 := fun hd => by have := Nat.le_of_dvd one_pos hd; omega
  have key := curvature_odd (c := 1) hR h hodd hndvd (by simpa using hx)
  simp only [Nat.cast_one] at key
  have hroot := wellsQ_root (d / 2) (A := A) (by omega) (j := 0) (Or.inl rfl)
  rw [anchor_zero] at hroot
  obtain ⟨hval, hsec⟩ := wellsP_at_root (by positivity) hroot
  rw [hval] at key
  have hQ := wellsQ_deriv_zero (n := d / 2) hA
  have hQ2 : (A : ℝ) ^ 2 ≤ (derivative (wellsQ (d / 2) A)).eval (1 / (A : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hA0.le hQ 2
    rwa [sq_abs] at this
  have h2 : 2 * (A : ℝ) ^ 2 ≤ R * (R - 1) * (1 / (A : ℝ)) ^ d * A ^ 2 * 4 ^ l.depth := by
    calc
      2 * (A : ℝ) ^ 2 ≤ (derivative (derivative (wellsP d A))).eval (1 / (A : ℝ)) := by
        linarith
      _ ≤ |(derivative (derivative (wellsP d A))).eval (1 / (A : ℝ))| := le_abs_self _
      _ ≤ _ := key
  have hinv : (1 / (A : ℝ)) ^ d * A ^ d = 1 := by
    rw [← mul_pow, one_div_mul_cancel hA0.ne', one_pow]
  have hAd : (0 : ℝ) < A ^ d := by positivity
  have hA2 : (0 : ℝ) < A ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hAd.le
  have e : (R : ℝ) * (R - 1) * (1 / (A : ℝ)) ^ d * A ^ 2 * 4 ^ l.depth * A ^ d =
      R * (R - 1) * 4 ^ l.depth * A ^ 2 := by
    calc
      _ = R * (R - 1) * 4 ^ l.depth * A ^ 2 * ((1 / (A : ℝ)) ^ d * A ^ d) := by ring
      _ = _ := by rw [hinv, mul_one]
  rw [e] at h3
  nlinarith

/-- Per cell, a rational well `x_j = (n + j) / b`: a cell of depth `D` holding it with
coefficients `≥ 0` at a degree `R ≥ natDegree P` has `A^2 2^d ≤ 32 R (R - 1) 4^D`. -/
theorem wells_cell_well {d A R j : ℕ} (hA : 8 ≤ A) (hj : j ∈ Finset.Ico 1 (d / 2))
    (hR : (wellsP d A).natDegree ≤ R) {l : Leaf}
    (h : ∀ k, 0 ≤ restricted R (wellsP d A) l.low l.width k)
    (hx : (((d / 2 + j : ℕ) : ℝ) / (4 * (d / 2) + 1 : ℕ)) ∈ Set.Icc l.low l.high) :
    (A : ℝ) ^ 2 * 2 ^ d ≤ 32 * (R * (R - 1)) * 4 ^ l.depth := by
  set n := d / 2
  set b : ℝ := ((4 * n + 1 : ℕ) : ℝ)
  have hb : 0 < b := by positivity
  set x : ℝ := ((n + j : ℕ) : ℝ) / b
  obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
  have hodd : Odd (4 * n + 1) := ⟨2 * n, by ring⟩
  have hndvd : ¬ (4 * n + 1) ∣ (n + j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have key := curvature_odd hR h hodd hndvd hx
  have hroot : (wellsQ n A).eval x = 0 := by
    have := wellsQ_root n (A := A) (by omega) (j := j) (Or.inr hj)
    rwa [anchor_pos (by omega)] at this
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    simp only [x, b]
    rw [div_le_div_iff₀ hb (by norm_num)]
    have : 2 * ((n + j : ℕ) : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  obtain ⟨hval, hsec⟩ := wellsP_at_root hx0 hroot
  rw [hval] at key
  have hQ := wellsQ_deriv_well hA hj
  have hA' : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hQ2 : (b * A / 8) ^ 2 ≤ (derivative (wellsQ n A)).eval x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hQ 2
    rw [sq_abs] at this
    exact this
  have hxd : x ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ hx0 hx2 d
  have hRR : (0 : ℝ) ≤ R * (R - 1) := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ R := by exact_mod_cast h0
      nlinarith
  have h4 : (0 : ℝ) ≤ b ^ 2 * 4 ^ l.depth := by positivity
  have h2 : 2 * (b * A / 8) ^ 2 ≤ R * (R - 1) * (1 / 2) ^ d * b ^ 2 * 4 ^ l.depth := by
    calc
      2 * (b * A / 8) ^ 2 ≤ (derivative (derivative (wellsP d A))).eval x := by linarith
      _ ≤ |(derivative (derivative (wellsP d A))).eval x| := le_abs_self _
      _ ≤ R * (R - 1) * x ^ d * b ^ 2 * 4 ^ l.depth := key
      _ = R * (R - 1) * (b ^ 2 * 4 ^ l.depth) * x ^ d := by ring
      _ ≤ R * (R - 1) * (b ^ 2 * 4 ^ l.depth) * (1 / 2) ^ d :=
        mul_le_mul_of_nonneg_left hxd (mul_nonneg hRR h4)
      _ = _ := by ring
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hb2 : (0 : ℝ) < b ^ 2 := by positivity
  have e : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
  have h3 := mul_le_mul_of_nonneg_right h2 h2d.le
  have e2 : (R : ℝ) * (R - 1) * (1 / 2) ^ d * b ^ 2 * 4 ^ l.depth * 2 ^ d =
      R * (R - 1) * b ^ 2 * 4 ^ l.depth := by
    calc
      _ = R * (R - 1) * b ^ 2 * 4 ^ l.depth * ((1 / 2 : ℝ) ^ d * 2 ^ d) := by ring
      _ = _ := by rw [e, mul_one]
  rw [e2] at h3
  nlinarith

theorem anchor_bounds {n A j : ℕ} (hn : 2 ≤ n) (hA : 8 * (4 * n + 1) ≤ A)
    (hj : j = 0 ∨ j ∈ Finset.Ico 1 n) : 0 < anchor n A j ∧ anchor n A j < 1 := by
  have hA0 : (1 : ℝ) < A := by exact_mod_cast (by omega : 1 < A)
  rcases hj with rfl | hj
  · rw [anchor_zero]
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hA0⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [anchor_pos (by omega)]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : n + j < 4 * n + 1)

/-- Distinct anchors are at least `1 / b` apart. -/
theorem anchor_sep {n A j k : ℕ} (hA : 8 * (4 * n + 1) ≤ A)
    (hj : j = 0 ∨ j ∈ Finset.Ico 1 n) (hk : k = 0 ∨ k ∈ Finset.Ico 1 n) (hjk : j ≠ k) :
    1 / ((4 * n + 1 : ℕ) : ℝ) ≤ |anchor n A j - anchor n A k| := by
  have hb : (0 : ℝ) < ((4 * n + 1 : ℕ) : ℝ) := by positivity
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hinv : 1 / (A : ℝ) ≤ 1 / (8 * ((4 * n + 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hA0 (by positivity)]
    have : ((8 * (4 * n + 1) : ℕ) : ℝ) ≤ A := by exact_mod_cast hA
    push_cast at this ⊢
    linarith
  -- a well against the anchor `1/A`
  have hwell : ∀ i, i ∈ Finset.Ico 1 n →
      1 / ((4 * n + 1 : ℕ) : ℝ) ≤ anchor n A i - anchor n A 0 := by
    intro i hi
    obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
    rw [anchor_pos (by omega), anchor_zero]
    have hni : (n : ℝ) + 1 ≤ ((n + i : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + i)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e : ((n + i : ℕ) : ℝ) / ((4 * n + 1 : ℕ) : ℝ) - 1 / (8 * ((4 * n + 1 : ℕ) : ℝ)) -
        1 / ((4 * n + 1 : ℕ) : ℝ) = (8 * ((n + i : ℕ) : ℝ) - 9) / (8 * ((4 * n + 1 : ℕ) : ℝ)) := by
      field_simp
      ring
    have : 0 ≤ (8 * ((n + i : ℕ) : ℝ) - 9) / (8 * ((4 * n + 1 : ℕ) : ℝ)) := by
      apply div_nonneg _ (by positivity)
      have : (1 : ℝ) ≤ n := by
        have := (Finset.mem_Ico.mp hi).2
        exact_mod_cast (by omega : 1 ≤ n)
      linarith
    linarith
  rcases hj with rfl | hj <;> rcases hk with rfl | hk
  · exact absurd rfl hjk
  · have h := hwell k hk
    have hp : (0 : ℝ) < 1 / ((4 * n + 1 : ℕ) : ℝ) := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h
  · have h := hwell j hj
    have hp : (0 : ℝ) < 1 / ((4 * n + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg (by linarith)]
    exact h
  · obtain ⟨hj1, -⟩ := Finset.mem_Ico.mp hj
    obtain ⟨hk1, -⟩ := Finset.mem_Ico.mp hk
    rw [anchor_pos (by omega), anchor_pos (by omega), ← sub_div, abs_div, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    push_cast
    rw [show (n : ℝ) + j - (n + k) = j - k by ring]
    rcases lt_or_gt_of_ne hjk with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith

/-- The depth-`D` cell holding a point of `[0, 1)`. -/
def cellAt (x : ℝ) (D : ℕ) : Leaf := ⟨D, ⌊x * 2 ^ D⌋₊⟩

theorem cellAt_spec {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (D : ℕ) :
    (cellAt x D).index < 2 ^ (cellAt x D).depth ∧
      x ∈ Set.Icc (cellAt x D).low (cellAt x D).high := by
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [cellAt]
    exact (Nat.floor_lt (by positivity)).mpr (by push_cast; nlinarith)
  · simp only [cellAt, Leaf.low]
    rw [div_le_iff₀ h2]
    exact Nat.floor_le (by positivity)
  · rw [Leaf.high_eq]
    simp only [cellAt]
    rw [le_div_iff₀ h2]
    exact (Nat.lt_floor_add_one _).le

/-- Two points of one cell are at most its width apart. -/
theorem cell_close {l : Leaf} {x y : ℝ} (hx : x ∈ Set.Icc l.low l.high)
    (hy : y ∈ Set.Icc l.low l.high) : |x - y| ≤ 1 / 2 ^ l.depth := by
  have : l.high = l.low + 1 / 2 ^ l.depth := rfl
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- W5, the leaf count for the wells family below the common depth `C`, `2b ≤ 2^C`: for depths
`E₀`, `E₁` with `R (R - 1) 4^E₀ < 2 A^d` and `32 R (R - 1) 4^E₁ < A^2 2^d`, every dyadic tiling
whose leaves pass at degrees chosen per leaf in `[natDegree P, R]` has at least
`1 + (E₀ + 1 - C) + (n - 1)(E₁ + 1 - C)` leaves (truncated subtraction). Each anchor's cells of
depth `C` to its `E` are rejected, and at depth `≥ C` no cell holds two anchors. -/
theorem wells_leaves {d A R C E₀ E₁ : ℕ} (hd : 4 ≤ d) (hA : 8 * (4 * (d / 2) + 1) ≤ A)
    (hodd : Odd A) (hR : (wellsP d A).natDegree ≤ R) (hC : 2 * (4 * (d / 2) + 1) ≤ 2 ^ C)
    (h0 : (R : ℝ) * (R - 1) * 4 ^ E₀ < 2 * A ^ d)
    (h1 : 32 * ((R : ℝ) * (R - 1)) * 4 ^ E₁ < A ^ 2 * 2 ^ d) {leaves : List Leaf}
    (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N, (wellsP d A).natDegree ≤ N ∧ N ≤ R ∧
      LeafPositive N (wellsP d A) l) :
    1 + (E₀ + 1 - C) + (d / 2 - 1) * (E₁ + 1 - C) ≤ leaves.length := by
  classical
  set n := d / 2 with hn_def
  have hn : 2 ≤ n := by omega
  have hacc' : ∀ l ∈ leaves, LeafPositive R (wellsP d A) l := fun l hl => by
    obtain ⟨N, hN, hNR, hp⟩ := hacc l hl
    exact passes_mono hN hNR hp
  obtain ⟨hfin, hlen, -⟩ := accepting_length hR ht hacc'
  have hRR : (0 : ℝ) ≤ R * (R - 1) := by
    rcases Nat.eq_zero_or_pos R with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ R := by exact_mod_cast h
      nlinarith
  let S : Finset (ℕ × ℕ) := ({0} ×ˢ Finset.Icc C E₀) ∪ (Finset.Ico 1 n ×ˢ Finset.Icc C E₁)
  let f : ℕ × ℕ → Leaf := fun jD => cellAt (anchor n A jD.1) jD.2
  have hS : ∀ jD ∈ S, (jD.1 = 0 ∨ jD.1 ∈ Finset.Ico 1 n) ∧ C ≤ jD.2 ∧
      (jD.1 = 0 → jD.2 ≤ E₀) ∧ (jD.1 ≠ 0 → jD.2 ≤ E₁) := by
    intro jD hjD
    rcases Finset.mem_union.mp hjD with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
      have h1' := Finset.mem_singleton.mp h1
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h2
      exact ⟨Or.inl h1', h3, fun _ => h4, fun h => absurd h1' h⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h2
      have : jD.1 ≠ 0 := by have := (Finset.mem_Ico.mp h1).1; omega
      exact ⟨Or.inr h1, h3, fun h => absurd h this, fun _ => h4⟩
  have hspec : ∀ jD ∈ S, (f jD).index < 2 ^ (f jD).depth ∧
      anchor n A jD.1 ∈ Set.Icc (f jD).low (f jD).high := by
    intro jD hjD
    obtain ⟨hj, -⟩ := hS jD hjD
    obtain ⟨ha0, ha1⟩ := anchor_bounds hn (by omega) hj
    exact cellAt_spec ha0.le ha1 jD.2
  have hsub : ((S.image f : Finset Leaf) : Set Leaf) ⊆ Greedy.Rejected R (wellsP d A) := by
    intro c hc
    obtain ⟨jD, hjD, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hj, hCD, hE0, hE1⟩ := hS jD hjD
    obtain ⟨hidx, hx⟩ := hspec jD hjD
    refine ⟨hidx, fun hpass => ?_⟩
    have hdepth : (f jD).depth = jD.2 := rfl
    rcases hj with hj0 | hjw
    · have hx' : 1 / (A : ℝ) ∈ Set.Icc (f jD).low (f jD).high := by
        rw [← anchor_zero n A, ← hj0]
        exact hx
      have key := wells_cell_zero hA hodd hR hpass.1 hx'
      rw [hdepth] at key
      have h4 : (4 : ℝ) ^ jD.2 ≤ 4 ^ E₀ := pow_le_pow_right₀ (by norm_num) (hE0 hj0)
      nlinarith [mul_le_mul_of_nonneg_left h4 hRR]
    · have hj0 : jD.1 ≠ 0 := by have := (Finset.mem_Ico.mp hjw).1; omega
      have hx' : (((d / 2 + jD.1 : ℕ) : ℝ) / (4 * (d / 2) + 1 : ℕ)) ∈
          Set.Icc (f jD).low (f jD).high := by
        rw [← anchor_pos hj0]
        exact hx
      have key := wells_cell_well (by omega) hjw hR hpass.1 hx'
      rw [hdepth] at key
      have h4 : (4 : ℝ) ^ jD.2 ≤ 4 ^ E₁ := pow_le_pow_right₀ (by norm_num) (hE1 hj0)
      nlinarith [mul_le_mul_of_nonneg_left h4 hRR]
  have hinj : Set.InjOn f S := by
    intro jD hjD kD hkD heq
    have hdep : jD.2 = kD.2 := congrArg Leaf.depth heq
    obtain ⟨hj, hCj, -, -⟩ := hS jD hjD
    obtain ⟨hk, -, -, -⟩ := hS kD hkD
    have hxj := (hspec jD hjD).2
    have hxk := (hspec kD hkD).2
    rw [heq] at hxj
    by_contra hne
    have hjk : jD.1 ≠ kD.1 := fun h => hne (Prod.ext h hdep)
    have hsep := anchor_sep (by omega) hj hk hjk
    have hclose := cell_close hxj hxk
    have hw : 1 / (2 : ℝ) ^ (f kD).depth < 1 / ((4 * n + 1 : ℕ) : ℝ) := by
      have hdk : (f kD).depth = kD.2 := rfl
      rw [hdk, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      have hCk : C ≤ kD.2 := hdep ▸ hCj
      have : 2 ^ C ≤ 2 ^ kD.2 := Nat.pow_le_pow_right (by norm_num) hCk
      have : ((4 * n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ kD.2 := by
        have : 4 * n + 1 < 2 ^ kD.2 := by omega
        exact_mod_cast this
      exact this
    linarith
  have hcardS : S.card = (E₀ + 1 - C) + (n - 1) * (E₁ + 1 - C) := by
    rw [Finset.card_union_of_disjoint]
    · simp [Finset.card_product, Nat.card_Icc, Nat.card_Ico]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have a := (Finset.mem_product.mp hx1).1
      have b := (Finset.mem_product.mp hx2).1
      rw [Finset.mem_singleton] at a
      have := (Finset.mem_Ico.mp b).1
      omega
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hcardS] at hle
  omega


/-- Coefficientwise domination: `|f_i| ≤ g_i` for every `i`. -/
def Dom (f g : ℤ[X]) : Prop := ∀ i, |f.coeff i| ≤ g.coeff i

theorem Dom.nonneg {f g : ℤ[X]} (h : Dom f g) (i : ℕ) : 0 ≤ g.coeff i :=
  (abs_nonneg _).trans (h i)

theorem Dom.add {f g f' g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f + f') (g + g') :=
  fun i => by
    rw [coeff_add, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

theorem Dom.mul {f g f' g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f * f') (g * g') :=
  fun i => by
    rw [coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (h _) (h' _) (abs_nonneg _) (h.nonneg _)

theorem Dom.refl_of_nonneg {g : ℤ[X]} (hg : ∀ i, 0 ≤ g.coeff i) : Dom g g :=
  fun i => (abs_of_nonneg (hg i)).le

theorem Dom.prod {ι : Type*} (s : Finset ι) {f g : ι → ℤ[X]} (h : ∀ i ∈ s, Dom (f i) (g i)) :
    Dom (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Dom.pow {f g : ℤ[X]} (h : Dom f g) (k : ℕ) : Dom (f ^ k) (g ^ k) := by
  induction k with
  | zero =>
    intro i
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem dom_linear (a c : ℤ) : Dom (C a * X - C c) (C |a| * X + C |c|) := by
  intro i
  simp only [coeff_sub, coeff_add, coeff_C_mul_X, coeff_C]
  split_ifs <;> simp_all

/-- A coefficient of a polynomial with nonnegative coefficients is at most its value at `1`. -/
theorem coeff_le_eval_one {g : ℤ[X]} (hg : ∀ i, 0 ≤ g.coeff i) (i : ℕ) :
    g.coeff i ≤ g.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hi : i ≤ g.natDegree
  · exact Finset.single_le_sum (fun j _ => hg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    exact Finset.sum_nonneg fun j _ => hg j

/-- The integer wells polynomial `Q = (A X - 1) ∏_{1 ≤ j < n} (b X - (n + j))`, `b = 4n + 1`. -/
def wellsQZ (n A : ℕ) : ℤ[X] :=
  (C (A : ℤ) * X - C 1) * ∏ j ∈ Finset.Ico 1 n, (C ((4 * n + 1 : ℕ) : ℤ) * X - C ((n + j : ℕ) : ℤ))

def wellsPZ (d A : ℕ) : ℤ[X] := wellsQZ (d / 2) A ^ 2 + X ^ d

/-- The height bound: every coefficient of `P` has absolute value at most
`1 + (A + 1)^2 (2b)^(2(n - 1))`. -/
theorem wellsPZ_height (d A : ℕ) (i : ℕ) :
    |(wellsPZ d A).coeff i| ≤
      1 + ((A : ℤ) + 1) ^ 2 * (2 * (4 * ((d / 2 : ℕ) : ℤ) + 1)) ^ (2 * (d / 2 - 1)) := by
  set n := d / 2
  set Qp : ℤ[X] := (C |(A : ℤ)| * X + C |(1 : ℤ)|) *
    ∏ j ∈ Finset.Ico 1 n, (C |((4 * n + 1 : ℕ) : ℤ)| * X + C |((n + j : ℕ) : ℤ)|)
  have hQ : Dom (wellsQZ n A) Qp :=
    (dom_linear _ _).mul (Dom.prod _ fun j _ => dom_linear _ _)
  have hXd : Dom (X ^ d) (X ^ d) := Dom.refl_of_nonneg fun j => by
    rw [coeff_X_pow]; split_ifs <;> norm_num
  have hP : Dom (wellsPZ d A) (Qp ^ 2 + X ^ d) := (hQ.pow 2).add hXd
  have hQ2 : ∀ j, 0 ≤ (Qp ^ 2).coeff j := (hQ.pow 2).nonneg
  have hev : (Qp ^ 2).eval 1 ≤ ((A : ℤ) + 1) ^ 2 * (2 * (4 * n + 1)) ^ (2 * (n - 1)) := by
    have e : Qp.eval 1 = ((A : ℤ) + 1) * ∏ j ∈ Finset.Ico 1 n, ((4 * n + 1 : ℤ) + (n + j)) := by
      simp only [Qp, eval_mul, eval_add, eval_C, eval_X, mul_one, eval_prod]
      push_cast
      rw [abs_of_nonneg (by positivity), abs_one]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hprod : ∏ j ∈ Finset.Ico 1 n, ((4 * n + 1 : ℤ) + (n + j)) ≤
        (2 * (4 * n + 1)) ^ (n - 1) := by
      calc
        _ ≤ ∏ j ∈ Finset.Ico 1 n, (2 * (4 * n + 1 : ℤ)) := by
          refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
          have := (Finset.mem_Ico.mp hj).2
          have : (j : ℤ) < n := by exact_mod_cast this
          linarith
        _ = _ := by rw [Finset.prod_const, Nat.card_Ico]
    have hp0 : 0 ≤ ∏ j ∈ Finset.Ico 1 n, ((4 * n + 1 : ℤ) + (n + j)) :=
      Finset.prod_nonneg fun j _ => by positivity
    rw [eval_pow, e, mul_pow, pow_mul' _ 2 (n - 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hprod 2) (by positivity)
  calc
    |(wellsPZ d A).coeff i| ≤ (Qp ^ 2 + X ^ d).coeff i := hP i
    _ = (Qp ^ 2).coeff i + (X ^ d : ℤ[X]).coeff i := coeff_add _ _ _
    _ ≤ (Qp ^ 2).eval 1 + 1 := by
      refine add_le_add (coeff_le_eval_one hQ2 i) ?_
      rw [coeff_X_pow]; split_ifs <;> norm_num
    _ ≤ _ := by linarith

theorem wellsQZ_natDegree_le {n : ℕ} (hn : 1 ≤ n) (A : ℕ) : (wellsQZ n A).natDegree ≤ n := by
  have h1 : (C (A : ℤ) * X - C 1).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ j ∈ Finset.Ico 1 n,
      (C ((4 * n + 1 : ℕ) : ℤ) * X - C ((n + j : ℕ) : ℤ))).natDegree ≤ n - 1 := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.Ico 1 n, 1 := Finset.sum_le_sum fun j _ => by compute_degree
      _ = n - 1 := by simp
  unfold wellsQZ
  exact natDegree_mul_le.trans (by omega)

/-- `P = Q^2 + X^d` has degree exactly `d`: for odd `d` the square has degree `≤ d - 1`; for even
`d = 2n` its coefficient of `X^d` is `Q_n^2 + 1 ≠ 0`. -/
theorem wellsPZ_natDegree {d : ℕ} (hd : 2 ≤ d) (A : ℕ) : (wellsPZ d A).natDegree = d := by
  unfold wellsPZ
  rcases Nat.even_or_odd d with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hdn : (n + n) / 2 = n := by omega
    rw [hdn]
    have hQ := wellsQZ_natDegree_le (n := n) (by omega) A
    have hQ2 : (wellsQZ n A ^ 2).natDegree ≤ 2 * n :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hQ)
    refine le_antisymm ((natDegree_add_le _ _).trans (by rw [natDegree_X_pow]; omega)) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, coeff_X_pow_self, show n + n = 2 * n by ring,
      coeff_pow_of_natDegree_le hQ]
    positivity
  · have hdn : (2 * n + 1) / 2 = n := by omega
    rw [hdn]
    have hQ := wellsQZ_natDegree_le (n := n) (by omega) A
    have hQ2 : (wellsQZ n A ^ 2).natDegree ≤ 2 * n :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hQ)
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]

theorem wellsPZ_map (d A : ℕ) :
    (wellsPZ d A).map (Int.castRingHom ℝ) = wellsP d A := by
  simp only [wellsPZ, wellsP, wellsQZ, wellsQ, wellsW, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_X, map_natCast,
    map_one, Polynomial.map_natCast, Polynomial.map_one]

theorem wellsPZ_aeval (d A : ℕ) (u : ℝ) :
    aeval u (wellsPZ d A) = (wellsQ (d / 2) A).eval u ^ 2 + u ^ d := by
  rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, wellsPZ_map]
  simp [wellsP]

/-- `P > 0` on `[0, 1]`: `P(0) = Q(0)^2 > 0`, and `P(u) ≥ u^d > 0` for `u > 0`. -/
theorem wellsPZ_pos (d A : ℕ) (hd : 1 ≤ d) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (wellsPZ d A) := by
  intro u hu
  rw [wellsPZ_aeval]
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · subst h0
    have hQ0 : (wellsQ (d / 2) A).eval 0 ≠ 0 := by
      rw [wellsQ_eval, wellsW_eval]
      simp only [mul_zero, zero_sub, neg_mul, one_mul, neg_ne_zero]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have : (0 : ℝ) < ((d / 2 + j : ℕ) : ℝ) := by
        have := (Finset.mem_Ico.mp hj).1
        exact_mod_cast (by omega : 0 < d / 2 + j)
      linarith
    have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hQ0))
    rw [zero_pow (by omega), add_zero]
    exact this
  · have := pow_pos h0 d
    positivity

theorem wellsP_natDegree {d : ℕ} (hd : 2 ≤ d) (A : ℕ) : (wellsP d A).natDegree = d := by
  rw [← wellsPZ_map, natDegree_map_eq_of_injective (RingHom.injective_int _),
    wellsPZ_natDegree hd]

/-- W5 with explicit parameters: `A = 2^s + 1`, formal degrees per leaf in `[d, R]`,
`R ≤ 2^γ`, `2b ≤ 2^C`, `8b ≤ 2^s`, `γ + C + 3 ≤ s`. Every accepted dyadic tiling has at least
`1 + (⌊s d / 2⌋ - γ + 1 - C) + (n - 1)(s - γ - 2 - C)` leaves. -/
theorem wells_explicit {d s R γ C : ℕ} (hd : 4 ≤ d) (hC : 2 * (4 * (d / 2) + 1) ≤ 2 ^ C)
    (hs8 : 8 * (4 * (d / 2) + 1) ≤ 2 ^ s) (hRγ : R ≤ 2 ^ γ) (hsγ : γ + C + 3 ≤ s)
    {leaves : List Leaf} (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N, d ≤ N ∧ N ≤ R ∧ LeafPositive N (wellsP d (2 ^ s + 1)) l) :
    1 + (s * d / 2 - γ + 1 - C) + (d / 2 - 1) * (s - γ - 2 - C) ≤ leaves.length := by
  set A := 2 ^ s + 1 with hA_def
  have hs3 : 3 ≤ s := by omega
  have hodd : Odd A := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hA8 : 8 * (4 * (d / 2) + 1) ≤ A := by omega
  have hdeg := wellsP_natDegree (by omega : 2 ≤ d) A
  obtain ⟨l₀, hl₀, -⟩ := ht.covers 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨N₀, hN₀, hN₀R, -⟩ := hacc l₀ hl₀
  have hdR : d ≤ R := hN₀.trans hN₀R
  have hacc' : ∀ l ∈ leaves, ∃ N, (wellsP d A).natDegree ≤ N ∧ N ≤ R ∧
      LeafPositive N (wellsP d A) l := fun l hl => by
    obtain ⟨N, hN, hNR, hp⟩ := hacc l hl
    exact ⟨N, by rw [hdeg]; exact hN, hNR, hp⟩
  have hR1 : 1 ≤ R := by omega
  have hRR : R * (R - 1) ≤ 4 ^ γ := by
    calc
      R * (R - 1) ≤ R * R := Nat.mul_le_mul_left R (Nat.sub_le R 1)
      _ ≤ 2 ^ γ * 2 ^ γ := Nat.mul_le_mul hRγ hRγ
      _ = 4 ^ γ := by rw [← mul_pow]; norm_num
  have hγE : γ + (s * d / 2 - γ) = s * d / 2 := by
    have : s ≤ s * d / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    omega
  have h0n : R * (R - 1) * 4 ^ (s * d / 2 - γ) < 2 * A ^ d := by
    calc
      R * (R - 1) * 4 ^ (s * d / 2 - γ) ≤ 4 ^ γ * 4 ^ (s * d / 2 - γ) :=
        Nat.mul_le_mul_right _ hRR
      _ = 4 ^ (s * d / 2) := by rw [← pow_add, hγE]
      _ = 2 ^ (2 * (s * d / 2)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (s * d) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
      _ = (2 ^ s) ^ d := by rw [← pow_mul]
      _ < A ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ 2 * A ^ d := by omega
  have h1n : 32 * (R * (R - 1)) * 4 ^ (s - γ - 3) < A ^ 2 * 2 ^ d := by
    have e : 4 ^ s = 64 * 4 ^ (s - 3) := by
      rw [show s = s - 3 + 3 by omega, pow_add]; norm_num; ring
    calc
      32 * (R * (R - 1)) * 4 ^ (s - γ - 3) ≤ 32 * 4 ^ γ * 4 ^ (s - γ - 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hRR)
      _ = 32 * 4 ^ (s - 3) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ < 4 ^ s := by rw [e]; have := Nat.one_le_pow (s - 3) 4 (by norm_num); omega
      _ = (2 ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ < A ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ ≤ A ^ 2 * 2 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
  have hcast : ((R * (R - 1) : ℕ) : ℝ) = (R : ℝ) * (R - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hR1, Nat.cast_one]
  have h0 : (R : ℝ) * (R - 1) * 4 ^ (s * d / 2 - γ) < 2 * (A : ℝ) ^ d := by
    rw [← hcast]
    exact_mod_cast h0n
  have h1 : 32 * ((R : ℝ) * (R - 1)) * 4 ^ (s - γ - 3) < (A : ℝ) ^ 2 * 2 ^ d := by
    rw [← hcast]
    exact_mod_cast h1n
  have key := wells_leaves (E₀ := s * d / 2 - γ) (E₁ := s - γ - 3) hd hA8 hodd
    (by rw [hdeg]; exact hdR) hC h0 h1 ht hacc'
  have e : s - γ - 3 + 1 - C = s - γ - 2 - C := by omega
  rw [e] at key
  exact key

/-- The height for `A = 2^s + 1`: every coefficient of `P` is at most `2^τ` in absolute value,
`τ = 2s + 3 + 2C(n - 1)` with `2b ≤ 2^C`. -/
theorem wells_height_pow {d s C : ℕ} (hC : 2 * (4 * (d / 2) + 1) ≤ 2 ^ C) (hs : 1 ≤ s)
    (i : ℕ) : |(wellsPZ d (2 ^ s + 1)).coeff i| ≤ 2 ^ (2 * s + 3 + 2 * C * (d / 2 - 1)) := by
  refine (wellsPZ_height d (2 ^ s + 1) i).trans ?_
  set n := d / 2
  have hA : (((2 ^ s + 1 : ℕ) : ℤ) + 1) ≤ 2 ^ (s + 1) := by
    push_cast
    have : (2 : ℤ) ≤ 2 ^ s := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
    rw [pow_succ]
    linarith
  have hb : (2 * (4 * (n : ℤ) + 1)) ≤ 2 ^ C := by exact_mod_cast hC
  have h1 : (((2 ^ s + 1 : ℕ) : ℤ) + 1) ^ 2 ≤ (2 ^ (s + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have h2 : (2 * (4 * (n : ℤ) + 1)) ^ (2 * (n - 1)) ≤ (2 ^ C) ^ (2 * (n - 1)) :=
    pow_le_pow_left₀ (by positivity) hb _
  have hY : (1 : ℤ) ≤ (2 ^ (s + 1)) ^ 2 * (2 ^ C) ^ (2 * (n - 1)) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have e : (2 : ℤ) ^ (2 * s + 3 + 2 * C * (n - 1)) =
      2 * ((2 ^ (s + 1)) ^ 2 * (2 ^ C) ^ (2 * (n - 1))) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    ring
  rw [e]
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

end LowerFamilies

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wells_cell_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wells_cell_zero

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wells_cell_well' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wells_cell_well

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wells_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wells_leaves

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_height

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_natDegree

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wellsPZ_pos

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wells_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wells_explicit

/-- info: 'Navier.Semantics.UnitSign.LowerFamilies.wells_height_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.LowerFamilies.wells_height_pow
