import Max.Hypotheses.PolyMax.Annulus.Powers

/-! # The smaller sign on one edge -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- Relative separation of two squared distances, insensitive to scale. -/
def gap (x y : ℂ) := ‖x - y‖ / max ‖x‖ ‖y‖

theorem gap_nonneg (x y : ℂ) : 0 ≤ gap x y := by unfold gap; positivity

theorem gap_le_two (x y : ℂ) : gap x y ≤ 2 := by
  exact div_le_of_le_mul₀ (by positivity) (by norm_num)
    ((norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)))

/-- Squared edge weight, normalized to one on equal positive radii. -/
def factor (z : ℂ) := ‖1 + z‖^2 / 4

theorem factor_nonneg (z : ℂ) : 0 ≤ factor z := by unfold factor; positivity

private theorem upper (z : ℂ) : factor z ≤ max 1 (‖z‖^2) := by
  have h : ‖1 + z‖ ≤ 1 + ‖z‖ := by simpa using norm_add_le (1 : ℂ) z
  unfold factor
  nlinarith only [sq_le_sq₀ (norm_nonneg _) ((norm_nonneg z).trans (le_add_of_nonneg_left
    zero_le_one)) |>.mpr h, sq_nonneg (‖z‖-1),
    le_max_left 1 (‖z‖^2),le_max_right 1 (‖z‖^2)]

private theorem identity {x y : ℂ} (ny : y ≠ 0) :
    ‖1 - (x/y)^2‖ = max 1 (‖x/y‖^2) * gap (x^2) (y^2) := by
  have py := pow_pos (norm_pos_iff.mpr ny) 2
  have mp := py.trans_le (le_max_right (‖x‖^2) _)
  have ha : max 1 (‖x/y‖^2) = max (‖x‖^2) (‖y‖^2) / ‖y‖^2 := by
    rw [norm_div,div_pow,← max_div_div_right py.le,div_self py.ne',max_comm]
  rw [ha,show 1 - (x/y)^2 = (y^2-x^2)/y^2 by field_simp,norm_div,norm_sub_rev,
    gap,norm_pow,norm_pow]
  field_simp

private theorem small (z : ℂ) : min (factor z) (factor (-z)) ≤ ‖1 - z^2‖ := by
  have id : factor z * factor (-z) = ‖1 - z^2‖^2 / 16 := by
    rw [factor,factor,← sub_eq_add_neg,div_mul_div_comm,← mul_pow,← norm_mul,
      show (1+z)*(1-z) = 1-z^2 by ring]
    norm_num
  have pos := le_min (factor_nonneg z) (factor_nonneg (-z))
  have h := mul_le_mul (min_le_left (factor z) (factor (-z))) (min_le_right ..)
    pos (factor_nonneg z)
  nlinarith only [h,id,sq_nonneg ‖1-z^2‖,pos,norm_nonneg (1-z^2)]

private theorem pair_bound {s t b d a T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hi : max s t ≤ b) (lo : min s t ≤ b*d) (hd : 0 ≤ d) (ha : 0 < a) (hT : 0 < T) :
    s^a + t^a ≤ b^a * Real.exp (Real.exp (-a * Real.log T) + T*d) := by
  have hb := hs.trans ((le_max_left _ t).trans hi)
  have hm := le_min hs ht
  have low : (min s t)^a ≤ b^a * (Real.exp (-a * Real.log T) + T*d) := by
    rcases le_total 1 (T*d) with big|little
    · have comp : min s t ≤ b := (min_le_left ..).trans ((le_max_left ..).trans hi)
      exact (Real.rpow_le_rpow hm comp ha.le).trans (le_mul_of_one_le_right
        (Real.rpow_nonneg hb a) (big.trans (le_add_of_nonneg_left (Real.exp_pos _).le)))
    have m : min s t ≤ b*T⁻¹ := lo.trans (mul_le_mul_of_nonneg_left
      (by rw [← one_div,le_div_iff₀ hT,mul_comm]; exact little) hb)
    have step := Real.rpow_le_rpow hm m ha.le
    rw [Real.mul_rpow hb (inv_nonneg.mpr hT.le),Real.rpow_def_of_pos (inv_pos.mpr hT),
      Real.log_inv,show -Real.log T * a = -a * Real.log T by ring] at step
    exact step.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hT.le hd))
      (Real.rpow_nonneg hb _))
  have high := Real.rpow_le_rpow (le_max_of_le_left hs) hi ha.le
  have id : s^a + t^a = (min s t)^a + (max s t)^a := by
    rcases le_total s t with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,add_comm]
  rw [id]
  refine (add_le_add low high).trans ?_
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.exp (-a * Real.log T) + T*d)) (Real.rpow_nonneg hb a)

/-- Charge only the upward change of squared modulus. This matters when
a different normalization cancels the denominator. -/
theorem edge_peak {x y : ℂ} (ny : y ≠ 0) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    factor (x/y)^a + factor (-(x/y))^a ≤
      Real.exp (a * Real.log (max 1 (‖x/y‖^2)) + (Real.exp (-a * Real.log T) + T*gap (x^2) (y^2))) := by
  have le := upper (-(x/y))
  rw [norm_neg] at le
  have lo := small (x/y)
  rw [identity ny] at lo
  have cmp := pair_bound (factor_nonneg _) (factor_nonneg _) (max_le (upper _) le) lo
    (gap_nonneg _ _) ha hT
  rw [Real.exp_add]
  refine cmp.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [mul_comm a,Real.exp_mul]
  rw [Real.exp_log (zero_lt_one.trans_le (le_max_left ..))]

/-- A small change of squared distances suppresses one choice of sign.
The other sign costs only the change of logarithmic scale. -/
theorem edge {x y : ℂ} (nx : x ≠ 0) (ny : y ≠ 0) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    factor (x/y)^a + factor (-(x/y))^a ≤
      Real.exp (a * |Real.log (‖x/y‖^2)| + (Real.exp (-a * Real.log T) + T*gap (x^2) (y^2))) := by
  refine (edge_peak ny ha hT).trans (Real.exp_le_exp.mpr (add_le_add_left
    (mul_le_mul_of_nonneg_left ?_ ha.le) _))
  have hp := pow_pos (norm_pos_iff.mpr (div_ne_zero nx ny)) 2
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left ..))]
  exact max_le (Real.one_le_exp (abs_nonneg _))
    ((Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr (le_abs_self _)))

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
