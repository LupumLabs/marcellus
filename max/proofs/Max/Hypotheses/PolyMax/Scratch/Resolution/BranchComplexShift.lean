import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexVector

/-! # Complex squared-distance changes

For a source at distance d, the affine denominator 1+shift is the
squared complex distance divided by d². The dot products are bilinear.
On the ball of radius rd the full change costs 7r and the derivative
of its quadratic part costs at most 6r/d.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexShift

open BranchComplexVector

set_option autoImplicit false
noncomputable section

def quad (d : ℝ) (z : V) := dot z z / (d:ℂ)^2

def shift (u : V) (d : ℝ) (z : V) := 2 * dot u z / (d:ℂ)^2 + quad d z

variable {r d : ℝ} {z w u : V}

theorem zero (u : V) (d : ℝ) : shift u d 0 = 0 := by simp [shift,quad,dot]

theorem quad_lip (dp : 0 < d) (hz : ‖z‖ ≤ r*d) (hw : ‖w‖ ≤ r*d) :
    ‖quad d z - quad d w‖ * d ≤ 6*r*‖z-w‖ := by
  have eq : dot z z - dot w w = dot z (z-w) + dot (z-w) w := by
    rw [sub_right,sub_left]
    abel
  rw [quad,quad,← sub_div,eq,norm_div,norm_pow,Complex.norm_of_nonneg dp.le,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) dp.le).trans ?_
  have l := (bound z (z-w)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (by norm_num)) (norm_nonneg _))
  have m := (bound (z-w) w).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  exact (mul_le_mul_of_nonneg_right (add_le_add l m) dp.le).trans_eq (by ring)

theorem shift_lip (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d)
    (hz : ‖z‖ ≤ r*d) (hw : ‖w‖ ≤ r*d) :
    ‖shift u d z - shift u d w‖ * d ≤ 7*‖z-w‖ := by
  have le : ‖2 * dot u (z-w) / (d:ℂ)^2‖ * d ≤ 6*‖z-w‖ := by
    rw [norm_div,norm_pow,Complex.norm_of_nonneg dp.le,norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h := (bound u (z-w)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left dist (by norm_num)) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      dp.le).trans_eq (by ring)
  rw [shift,shift,add_sub_add_comm,← sub_div,← mul_sub,← sub_right]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) dp.le).trans ?_
  rw [add_mul]
  linarith only [le,quad_lip dp hz hw,mul_le_mul_of_nonneg_right small (norm_nonneg (z-w)),
    norm_nonneg (z-w)]

theorem size (dp : 0 < d) (small : r ≤ 1/32) (dist : ‖u‖ ≤ d) (hz : ‖z‖ ≤ r*d) :
    ‖shift u d z‖ ≤ 7*r := by
  have h := shift_lip dp small dist hz (show ‖(0:V)‖ ≤ r*d by
    rw [norm_zero]
    exact (norm_nonneg _).trans hz)
  rw [zero,sub_zero,sub_zero] at h
  apply le_of_mul_le_mul_right _ dp
  exact h.trans ((mul_le_mul_of_nonneg_left hz (by norm_num)).trans_eq (by ring))

theorem smooth (u : V) (d : ℝ) (z : V) : DifferentiableAt ℂ (shift u d) z := by
  unfold shift quad dot
  fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexShift
