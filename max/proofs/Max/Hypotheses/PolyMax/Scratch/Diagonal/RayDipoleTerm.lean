import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleKernel
import Max.Hypotheses.PolyMax.Challenge.Gaps.Kernel

/-! # A translated pole minus a pole at the centre

Keep the whole difference as one term. Its Euler rate is −3 up to a
remainder with one extra distance ratio. This includes coincidence
and displacements as large as four times the radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTerm

open Conditioned.WeakSite RayEuler RayCrossover

set_option autoImplicit false
noncomputable section

variable {z w x c p : Space} {e : ℝ}

def error (q : ℝ) (z w : Space) :=
  derivative q z (w-z) + source q z - source q w

theorem upper (q : ℝ) (wp : 0 < ‖w‖) (le : ‖w‖ ≤ ‖z‖) :
    ‖source q z - source q w‖ ≤ 8 * (|q| * ‖z-w‖ / ‖w‖^3) := by
  have zp := wp.trans_le le
  by_cases small : ‖z-w‖ ≤ ‖w‖
  · apply (Challenge.Gaps.source_diff q (norm_pos_iff.mp zp) (norm_pos_iff.mp wp) small).trans
    rw [mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ wp.le le 3)) (by norm_num)
  apply (norm_sub_le ..).trans
  rw [norm_source q (norm_pos_iff.mp zp),norm_source q (norm_pos_iff.mp wp)]
  have hi := div_le_div_of_nonneg_left (abs_nonneg q)
    (by positivity : 0 < ‖w‖^2) (pow_le_pow_left₀ wp.le le 2)
  have h : |q| / ‖w‖^2 ≤ |q| * ‖z-w‖ / ‖w‖^3 := by
    field_simp
    exact mul_le_mul_of_nonneg_left (le_of_not_ge small) (abs_nonneg _)
  linarith only [hi,h,show 0 ≤ |q| / ‖w‖^2 by positivity]

theorem linear (q : ℝ) (wp : 0 < ‖w‖) (le : ‖w‖ ≤ ‖z‖) :
    ‖derivative q z (w-z)‖ ≤ 4 * (|q| * ‖z-w‖ / ‖w‖^3) := by
  have h := norm_le (norm_pos_iff.mp (wp.trans_le le)) q (w-z)
  simp only [jac,mass,sub_zero,dist_zero_right,norm_sub_rev w z,div_mul_eq_mul_div] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ wp.le le 3)) (by norm_num))

theorem small (q : ℝ) (wp : 0 < ‖w‖) (le : ‖w‖ ≤ ‖z‖) :
    ‖error q z w‖ ≤ 512 * (‖z-w‖ / ‖w‖) * (|q| * ‖z-w‖ / ‖w‖^3) := by
  rw [error,add_sub_assoc]
  by_cases near : ‖z-w‖ ≤ ‖w‖ / 2
  · have h := taylor (x := z) (p := 0) (c := w) q (norm_pos_iff.mp (wp.trans_le le))
      (by rw [dist_eq_norm,dist_zero_right]; linarith)
    rw [jac,force,force,mass,dist_zero_right,dist_eq_norm,sub_zero,sub_zero] at h
    rw [← neg_sub z w,map_neg,neg_add_eq_sub,norm_sub_rev]
    apply h.trans
    rw [div_mul_eq_mul_div,mul_comm]
    have pos := wp.trans_le le
    gcongr
  have b : 1/2 ≤ ‖z-w‖ / ‖w‖ := (le_div_iff₀ wp).mpr (by linarith)
  apply (norm_add_le ..).trans
  have h : (0:ℝ) ≤ |q| * ‖z-w‖ / ‖w‖^3 := by positivity
  linarith only [linear q wp le,upper q wp le,h,mul_le_mul_of_nonneg_right b h]

def bill (q : ℝ) (x c p : Space) := |q| * dist c p / dist x c ^ 3

theorem residual (q : ℝ) (rp : 0 < dist x c) (le : dist x c ≤ dist x p)
    (near : dist c p ≤ 4 * dist x c) (pay : tail (dist x c) (dist c p) ≤ e) :
    ‖jac q x p (x-c) - ((-2:ℝ) • force q x c +
      (-3:ℝ) • (force q x p - force q x c))‖ ≤ 8192 * e * bill q x c p := by
  have eq : jac q x p (x-c) - ((-2:ℝ) • force q x c +
      (-3:ℝ) • (force q x p - force q x c)) = error q (x-p) (x-c) := by
    conv_rhs => rw [error,map_sub,RayLog.euler]
    rw [jac,force,force]
    module
  rw [eq]
  have cmp := (div_le_iff₀ rp).mpr (near_rate rp dist_nonneg near pay)
  have err := small q (w := x-c) (z := x-p) (by rwa [← dist_eq_norm])
    (by rwa [← dist_eq_norm,← dist_eq_norm])
  rw [show x-p-(x-c) = c-p by abel,← dist_eq_norm,← dist_eq_norm] at err
  exact err.trans (mul_le_mul_of_nonneg_right (by linarith only [cmp])
    (show 0 ≤ bill q x c p by unfold bill; positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleTerm
