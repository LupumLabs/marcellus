import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-! # A truncated quadratic weight for local means -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Metric

set_option autoImplicit false
noncomputable section

variable {r : ℝ}

/-- The continuous density of mass 4π supported in the closed ball. -/
def weight (x : Space) (r : ℝ) (y : Space) : ℝ :=
  15 / (2*r^3) * max (1 - dist x y ^ 2 / r^2) 0

theorem weight_nonneg (x : Space) (hr : 0 < r) (y : Space) : 0 ≤ weight x r y :=
  mul_nonneg (by positivity) (le_max_right _ _)

theorem weight_le (x : Space) (hr : 0 < r) (y : Space) : weight x r y ≤ 15 / (2*r^3) := by
  unfold weight
  exact mul_le_of_le_one_right (by positivity)
    (max_le (sub_le_self _ (by positivity)) zero_le_one)

theorem weight_continuous (x : Space) (r : ℝ) : Continuous (weight x r) := by
  unfold weight
  fun_prop

theorem weight_eq_zero (x : Space) (hr : 0 < r) (y : Space) (h : r ≤ dist x y) :
    weight x r y = 0 := by
  have e := (one_le_div (by positivity : 0 < r^2)).mpr (pow_le_pow_left₀ hr.le h 2)
  rw [weight, max_eq_right (sub_nonpos.mpr e), mul_zero]

theorem weight_support (x : Space) (hr : 0 < r) :
    tsupport (weight x r) ⊆ closedBall x r := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall, dist_comm]
  exact le_of_not_gt fun gt => hy (weight_eq_zero x hr y gt.le)

theorem weight_compact (x : Space) (hr : 0 < r) : HasCompactSupport (weight x r) :=
  (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) (weight_support x hr)

private theorem truncate (x : Space) (hr : 0 < r) (y : Space) :
    weight x r y = 15 / (2*r^3) * (1 - min (dist x y) r ^ 2 / r^2) := by
  rcases le_total (dist x y) r with h|h
  · have e := (div_le_one (by positivity : 0 < r^2)).mpr
      (pow_le_pow_left₀ dist_nonneg h 2)
    rw [weight, min_eq_left h, max_eq_left (sub_nonneg.mpr e)]
  · rw [weight_eq_zero x hr y h, min_eq_right h, div_self (by positivity), sub_self, mul_zero]

theorem weight_lipschitz (x z : Space) (hr : 0 < r) (y : Space) :
    |weight x r y - weight z r y| ≤ 15 / r^4 * dist x z := by
  let a := min (dist x y) r
  let b := min (dist z y) r
  have close : |b - a| ≤ dist x z := by
    rw [abs_sub_comm]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_dist_sub_le x z y) (by simp))
  have low : 0 ≤ b + a := add_nonneg (le_min dist_nonneg hr.le) (le_min dist_nonneg hr.le)
  have high : b + a ≤ 2*r := by
    rw [two_mul]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)
  have diff : weight x r y - weight z r y = 15 / (2*r^5) * ((b-a) * (b+a)) := by
    rw [truncate x hr y, truncate z hr y]
    unfold a b
    field_simp
    ring
  rw [diff, abs_mul, abs_mul, abs_of_nonneg low, abs_of_nonneg (by positivity : 0 ≤ 15/(2*r^5))]
  calc
    _ ≤ 15 / (2*r^5) * (dist x z * (2*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul close high low dist_nonneg) (by positivity)
    _ = _ := by field_simp

end
end Max.Hypotheses.PolyMax.Energy.Mean
