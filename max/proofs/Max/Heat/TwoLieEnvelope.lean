import Max.Heat.RollingBoundConstants
import Max.Heat.TreeTwoLies

/-! # The quadratic envelope of the two-error obstruction -/

namespace Max.TreeTwoLies

open RollingBound

set_option autoImplicit false

noncomputable section

def offset : ℝ := (Real.sqrt 5 - 1) / 4

private def a : ℝ := (3 - Real.sqrt 5) / 4

theorem offset_pos : 0 < offset := by
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold offset
  linarith

private theorem a_pos : 0 < a :=
  div_pos (by rw [← alpha_sq]; exact pow_pos alpha_pos _) (by norm_num)

private theorem offset_sq : (2 * offset)^2 = 2 * a := by
  unfold offset a
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem scale : gamma^2 * a = 1 := by
  rw [gamma_sq, a]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Inverting the one-lie cost consumes at least a half-unit beyond
the square-root term. Keep the sign before squaring. -/
private theorem advance {y z : ℕ} {x : ℝ} (pos : 0 < x) (le : y ≤ z)
    (tri : 2*y ≤ (z-y)*(z-y-1))
    (limit : (z : ℝ) ≤ a*x^2 + 2*offset*x + 1/2) :
    (y : ℝ) ≤ a*x^2 := by
  by_contra! small
  have y0 : 0 < y := by exact_mod_cast (mul_pos a_pos (pow_pos pos 2)).trans small
  have r : 1 ≤ z-y := by
    by_contra! lt
    rw [show z-y = 0 by omega] at tri
    omega
  have t : 2*(y : ℝ) ≤ ((z : ℝ)-y)*(z-y-1) := by
    have q := Nat.cast_le (α := ℝ) |>.mpr tri
    push_cast [Nat.cast_sub r, Nat.cast_sub le] at q
    exact q
  have b : (z : ℝ) - y - 1/2 ≤ 2*offset*x := by linarith
  have lo : (y : ℝ) + 1 ≤ z := by exact_mod_cast (show y+1 ≤ z by omega)
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ (z : ℝ)-y-1/2) b 2
  rw [mul_pow (2 * offset), offset_sq] at sq
  linarith

private theorem envelope (e : ℕ) : (capacity e : ℝ) ≤ a * ((e : ℝ) - offset)^2 := by
  induction e with
  | zero =>
    rw [capacity, Nat.cast_zero]
    exact mul_nonneg a_pos.le (sq_nonneg _)
  | succ e ih =>
    rw [capacity]
    apply advance _ (inverse_le _) (inverse_bound _)
    · push_cast
      have rel : a + offset = 1/2 := by unfold a offset; ring
      linarith [congrArg (fun v => v * (e : ℝ)) rel, congrArg (fun v => v * offset) rel]
    · push_cast
      have := a_pos
      unfold a at this
      unfold offset
      linarith [Nat.cast_nonneg (α := ℝ) e]

theorem overhead {n e : ℕ} (pos : 0 < n) (ok : n ≤ capacity e) :
    gamma * Real.sqrt n + offset ≤ (e : ℝ) := by
  have he : 1 ≤ e := by
    cases e with
    | zero => rw [capacity] at ok; omega
    | succ => omega
  have h : (n : ℝ) ≤ a * ((e : ℝ) - offset)^2 :=
    (Nat.cast_le.mpr ok).trans (envelope e)
  have bound := mul_le_mul_of_nonneg_left h (sq_nonneg gamma)
  rw [← mul_assoc, scale, one_mul] at bound
  have sq : (gamma * Real.sqrt n)^2 ≤ ((e : ℝ) - offset)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact bound
  have small : offset < 1 := by
    have := a_pos
    unfold a at this
    unfold offset
    linarith
  have large : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith

end
end Max.TreeTwoLies
