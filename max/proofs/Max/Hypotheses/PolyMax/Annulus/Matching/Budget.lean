import Max.Hypotheses.PolyMax.Annulus.Matching.Pair
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Accumulating the cost of successive pairs

At size `m` the total weight grows by a factor at most `1 + O(m^(-1/3))`.
A cubic identity bounds the sum of these costs by a constant times `m^(2/3)`.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

set_option autoImplicit false

noncomputable section

/-- Constant in the exponential bound on the multiplicative weight increase. -/
def rate (C : ℕ) := 9 * (16 * (C+1)) * (4 * dimension C + 1)

private def root (m : ℕ) := (m : ℝ) ^ ((1 : ℝ)/3)

private theorem root_nonneg (m : ℕ) : 0 ≤ root m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem cube (m : ℕ) : root m ^ 3 = (m : ℝ) := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

private theorem root_mono : Monotone root := fun _ _ h =>
  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)

private theorem increment (m : ℕ) :
    1 ≤ 3 * root (m+1) * (root (m+1)^2 - root m^2) := by
  have aux (x y : ℝ) (py : 0 ≤ y) (le : y ≤ x) :
      x^3 - y^3 ≤ 3 * x * (x^2 - y^2) := by
    have h : 0 ≤ 2*x^2 + 2*x*y - y^2 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr le) h]
  have h := aux _ _ (root_nonneg m) (root_mono (Nat.le_succ m))
  rwa [cube, cube, Nat.cast_succ, add_sub_cancel_left] at h

/-- Exponential factor in the total weight bound for a set of `m` labels. -/
def factor (C m : ℕ) := Real.exp (rate C * root m ^ 2)

theorem one_le_factor (C m : ℕ) : 1 ≤ factor C m :=
  Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem root_le {m C k : ℕ} (size : m < 16 * (C+1) * (k+1)^3) :
    root m ≤ ((16 * (C+1) : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) := by
  apply (pow_le_pow_iff_left₀ (root_nonneg m) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [cube, mul_pow]
  exact_mod_cast size.le.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

/-- Tripling the weight on top of its current value for the separating
ranges is covered by the change in the exponential factor. -/
theorem factor_step {m C k L W : ℕ} (size : m+1 < 16 * (C+1) * (k+1)^3)
    (cheap : (k+1) * L ≤ (4*dimension C+1) * W) :
    ↑(W + 3 * L) * factor C m ≤ (W : ℝ) * factor C (m+1) := by
  let x := root (m+1)
  let y := root m
  have diff : 0 ≤ x^2-y^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (root_nonneg m) (root_mono (Nat.le_succ m)) _)
  have little : x * (L : ℝ) ≤ ↑(16 * (C+1) : ℕ) * (↑(4*dimension C+1 : ℕ) * W) := by
    calc
      _ ≤ (((16 * (C+1) : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ)) * L :=
        mul_le_mul_of_nonneg_right (root_le size) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast cheap) (Nat.cast_nonneg _)
  have lin : 3 * (L : ℝ) ≤ W * (rate C * (x^2-y^2)) := by
    have h : (rate C : ℝ) = 9 * ↑(16 * (C+1) : ℕ) * ↑(4*dimension C+1 : ℕ) := by
      simp only [rate, Nat.cast_mul, Nat.cast_ofNat]
    rw [h]
    have inc : 1 ≤ 3 * x * (x^2-y^2) := increment m
    linarith only [mul_le_mul_of_nonneg_right inc (Nat.cast_nonneg (α := ℝ) L),
      mul_le_mul_of_nonneg_right little diff]
  calc
    _ ≤ (W * (rate C * (x^2-y^2) + 1)) * Real.exp (rate C * y^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      push_cast
      linarith only [lin]
    _ ≤ W * Real.exp (rate C * (x^2-y^2)) * Real.exp (rate C * y^2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    _ = (W : ℝ) * factor C (m+1) := by
      rw [mul_assoc, ← Real.exp_add, ← mul_add, sub_add_cancel]
      rfl

/-- Constant in the final cubed crossing bound. -/
def budget (C : ℕ) := (2 * (8 * 2 ^ dimension C + rate C))^3

private theorem log_bound {n : ℕ} (pos : 0 < n) :
    Real.log ((n : ℝ) + 1) ≤ 4 * root n ^ 2 := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast pos
  have hr : 1 ≤ root n := by
    have h := root_mono (show 1 ≤ n from pos)
    simpa [root] using h
  calc
    _ ≤ Real.log (2 * (root n ^ 3)) := Real.log_le_log (by positivity)
      (by rw [cube]; linarith)
    _ = Real.log 2 + 3 * Real.log (root n) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by
      nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.log_le_sub_one_of_pos (show 0 < root n by linarith)]

/-- Convert a weighted result to the desired crossing estimate. -/
theorem budget_bound {n C W t : ℕ} (pos : 0 < n)
    (size : W ≤ (2 ^ dimension C + 1) * (n+1) ^ (2 ^ dimension C))
    (bound : (2 : ℝ)^t ≤ W * factor C n) :
    t^3 ≤ budget C * n^2 := by
  let d := 2 ^ dimension C
  have first : d+1 ≤ (n+1)^d :=
    (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (by omega) _)
  have total : W ≤ (n+1)^(d+d) := by
    rw [pow_add]
    exact size.trans (Nat.mul_le_mul_right _ first)
  have right : (2 : ℝ)^t ≤ ((n : ℝ)+1)^(d+d) * Real.exp (rate C * root n^2) :=
    bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast total) (Real.exp_pos _).le)
  have logs := Real.log_le_log (by positivity) right
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Nat.cast_add] at logs
  have half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have h : (t : ℝ) ≤ ↑(2 * (8 * d + rate C) : ℕ) * root n ^ 2 := by
    push_cast
    linarith only [logs, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_left (log_bound pos) (Nat.cast_nonneg (α := ℝ) d)]
  have cubed := pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 3, pow_mul, cube] at cubed
  exact_mod_cast cubed

end

end Max.Hypotheses.PolyMax.Annulus.Matching
