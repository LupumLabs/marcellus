import Navier.Analysis.ShearPeak
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Linear gain on the last tenth of the observation interval -/

namespace Navier.Shear

open Real Set

set_option autoImplicit false

theorem late_gain {t a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hl : 9/10 ≤ t)
    (ha : 0 ≤ a) (hs : a^2 = gainSq (exp (-t))) : a ∈ Icc (1.3 : ℝ) 1.47 := by
  let x := exp (-t)
  have lo : 0.36 ≤ x := by
    refine le_trans ?_ (exp_le_exp.mpr (neg_le_neg ht.2))
    have h := (abs_le.mp (exp_bound (x := -1) (n := 6) (by norm_num) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hi : x ≤ 0.407 := by
    refine le_trans (exp_le_exp.mpr (neg_le_neg hl)) ?_
    have h := (abs_le.mp (exp_bound (x := -(9/10)) (n := 8) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have left : 0.23 ≤ x - x^2 := by nlinarith only [lo, hi]
  have right : x - x^2 ≤ 0.242 := by nlinarith only [hi, sq_nonneg (x-0.407)]
  change a^2 = gainSq x at hs
  unfold gainSq at hs
  constructor
  · apply (sq_le_sq₀ (by norm_num) ha).mp
    linarith only [hs, sq_nonneg (x^2), sq_nonneg (2*(x^2-x^5)),
      pow_le_pow_left₀ (by norm_num) left 2]
  apply (sq_le_sq₀ ha (by norm_num)).mp
  have pos : 0 ≤ x := (exp_pos _).le
  have h : x^5 ≤ x^2 := pow_le_pow_of_le_one pos (by linarith only [hi]) (by decide)
  have cap : x^2 ≤ 0.166 := by linarith only [pow_le_pow_left₀ pos hi 2]
  linarith only [hs, pow_le_pow_left₀ (sq_nonneg x) cap 2,
    pow_le_pow_left₀ (show 0 ≤ x-x^2 by linarith only [left]) right 2,
    pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ (pow_nonneg pos 5)).trans cap) 2]

end Navier.Shear

/-- info: 'Navier.Shear.late_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.late_gain
