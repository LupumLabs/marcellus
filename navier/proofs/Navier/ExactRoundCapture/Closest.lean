import Navier.ExactRoundCapture.Spacing

/-! Compare across binades, including the finer grid immediately below a power of two. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

theorem spacing_mul (s t : ℕ) (order : s ≤ t) :
    spacing t = 2^(t - s) * spacing s := by
  rw [spacing, spacing, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

theorem spacing_mono : Monotone spacing := by
  intro a b le
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show (a : ℤ) - 1074 ≤ (b : ℤ) - 1074 by omega)

theorem spacing_succ (s : ℕ) : spacing (s + 1) = 2 * spacing s := by
  rw [spacing_mul s (s + 1) (by omega), Nat.add_sub_cancel_left, pow_one]

structure Preferred (x y z : ℝ) (n : ℕ) : Prop where
  minimal : |x - y| ≤ |x - z|
  even : |x - y| = |x - z| → y = z ∨ n % 2 = 0

namespace Nearest

variable {s n : ℕ} {x : ℝ} (h : Nearest (x / spacing s) n)
include h

theorem absolute :
    2 * |x - n * spacing s| ≤ spacing s ∧
      (2 * |x - n * spacing s| = spacing s → n % 2 = 0) := by
  have pos := spacing_pos s
  have eq : 2 * |x - n * spacing s| =
      |2 * (x / spacing s) - 2 * (n : ℝ)| * spacing s := by
    conv_rhs => rhs; rw [← abs_of_pos pos]
    rw [← abs_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ pos.ne', mul_assoc, ← mul_sub,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [eq]
  exact ⟨(mul_le_mul_of_nonneg_right h.distance pos.le).trans (one_mul _).le,
    fun e => h.midpoint (mul_right_cancel₀ pos.ne' (e.trans (one_mul _).symm))⟩

theorem same_grid (m : ℕ) : Preferred x (n * spacing s) (m * spacing s) n := by
  by_cases same : n = m
  · subst m
    exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  have gap : spacing s ≤ |n * spacing s - m * spacing s| := by
    have step : 1 ≤ |(n : ℝ) - m| := by
      rcases lt_or_gt_of_ne same with lt | gt
      · have lt' : (n : ℝ) + 1 ≤ m := by exact_mod_cast lt
        exact (show (1 : ℝ) ≤ -((n : ℝ) - m) by linarith).trans (neg_le_abs _)
      · have gt' : (m : ℝ) + 1 ≤ n := by exact_mod_cast gt
        exact (show (1 : ℝ) ≤ (n : ℝ) - m by linarith).trans (le_abs_self _)
    rw [← sub_mul, abs_mul, abs_of_pos (spacing_pos s)]
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right step (spacing_pos s).le)
  have total := gap.trans (abs_sub_le _ x _)
  rw [abs_sub_comm _ x] at total
  obtain ⟨near, even⟩ := h.absolute
  exact ⟨by linarith, fun eq => Or.inr (even (by linarith))⟩

/-- Coarser grid points are on the chosen lattice. Every finer grid
ends at or below its first normal point. -/
theorem compare (low : s = 0 ∨ 2^52 * spacing s ≤ x)
    {t m : ℕ} (valid : Valid .binary64 t m) :
    Preferred x (n * spacing s) (m * spacing t) n := by
  rcases le_or_gt s t with le | lt
  · rw [spacing_mul s t le, ← mul_assoc]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h.same_grid (m * 2^(t - s))
  have left := low.resolve_left (by omega)
  have endAt : (m : ℝ) * spacing t ≤ 2 ^ 52 * spacing s := by
    have bound : m ≤ 2 * 2 ^ 52 := valid.2.1
    have mt : (m : ℝ) ≤ 2 * 2 ^ 52 := by exact_mod_cast bound
    have upper := spacing_mono (show t + 1 ≤ s from lt)
    rw [spacing_succ] at upper
    linarith only [mul_le_mul_of_nonneg_right mt (spacing_pos t).le, upper]
  have first : Preferred x (n * spacing s) (2 ^ 52 * spacing s) n := by
    rw [← show (↑(2 ^ 52 : ℕ) : ℝ) = 2 ^ 52 by norm_num]
    exact h.same_grid _
  rcases endAt.eq_or_lt with eq | strict
  · rwa [eq]
  have further : |x - (2 ^ 52 * spacing s)| < |x - m * spacing t| := by
    rw [abs_of_nonneg (sub_nonneg.mpr left), abs_of_nonneg (sub_nonneg.mpr (endAt.trans left))]
    exact sub_lt_sub_left strict _
  have best := first.minimal.trans_lt further
  exact ⟨best.le, fun eq => (best.ne eq).elim⟩

end Nearest

/-- info: 'Navier.ExactRoundCapture.Nearest.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nearest.compare

end
end Navier.ExactRoundCapture
