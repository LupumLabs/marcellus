import Mhd.Kyp.Hall.Locality.AngleSine

/-!
# Physical rate expansion through order seven

For a normalized budget within `sin(x)^10/100` of the ninth-degree
jet, the physical rate in units of `√(147/32)` differs from the formula
below by at most `x^8/10` when `0 < x ≤ 1/2`.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

open Real
open Angle (numerator ratio_error sinc_error numerator_bounds)

def angle (x : ℝ) :=
  1/x^2 + 5/24 + 9977*x^2/94080 + 25*√21*x^3/10976 - 78541*x^4/9483264 -
    425*√21*x^5/230496 + 59342519*x^6/7586611200 + 19455*√21*x^7/17210368

private theorem to_angle {x z : ℝ} (hx : 0 < x) (h : x^2 = 21*z^2)
    (hz : √21*x = 21*z) : x^2*angle x = numerator z := by
  have ho (n : ℕ) : √21*x*(x^2)^n = 21*z*(21*z^2)^n := by rw [hz,h]
  have he (n : ℕ) := congrArg (fun a => a^n) h
  unfold numerator angle
  rw [mul_add,mul_add,mul_sub,mul_sub,mul_add,mul_add,mul_add,mul_div_cancel₀ _ (sq_pos_of_pos hx).ne']
  linarith only [h,he 2,he 3,he 4,ho 2,ho 3,ho 4]

private theorem sqrt_estimate {x r g a : ℝ} (hr : 1/2 ≤ r^2)
    (hg : 0 ≤ g) (ha : 1 ≤ a) (h : |g-a^2*r^4| ≤ x^10/40) :
    |√g-a*r^2| ≤ x^10/20 := by
  have hb : 1/2 ≤ √g+a*r^2 := by
    linarith only [sqrt_nonneg g,hr,mul_le_mul_of_nonneg_right ha (sq_nonneg r)]
  have he : |√g-a*r^2| * (√g+a*r^2) = |g-a^2*r^4| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ √g+a*r^2),← abs_mul]
    congr 1
    linarith only [sq_sqrt hg]
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (√g-a*r^2)),he,h]

theorem angle_bound {x g : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) (hg : 0 ≤ g)
    (hj : |g - jet (sin x / √21)| < (sin x)^10/100) :
    |√g / (sin x)^2 - angle x| ≤ x^8/10 := by
  let z := x/√21
  let r := sin x/x
  have hs : 0 < sin x := sin_pos_of_pos_of_le_two hx (by linarith)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/8 := by
    have h : 4 ≤ √21 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
      norm_num
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs' : x^2 = 21*z^2 := by
    unfold z
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
    ring
  have ht : √21*x = 21*z := by
    unfold z
    field_simp
    exact sq_sqrt (by norm_num)
  have hr : 5/6 ≤ r := by
    apply (le_div_iff₀ hx).mpr
    have he := sin_gt_sub_cube hx (by linarith)
    linarith only [hx,he,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.le hu 2) hx.le]
  have hr' : |r| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ r)]
    exact (div_le_iff₀ hx).mpr (by simpa using sin_le hx.le)
  have hr₂ : 1/2 ≤ r^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2]
  have he := ratio_error hz hz' hr' (sinc_error hx (by linarith) hs')
  rw [show sin x / √21 = z*r by unfold z r; field_simp] at hj
  have h : |g-(numerator z)^2*r^4| ≤ x^10/40 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hj.le,abs_le.mp he,
      pow_le_pow_left₀ hs.le (sin_le hx.le) 10,congrArg (fun a => a^5) hs',pow_pos hx 10]
  have hb := sqrt_estimate hr₂ hg (numerator_bounds hz hz').1 h
  have hm : x^2*r^2 = sin x^2 := by unfold r; field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [← abs_of_pos (sq_pos_of_pos hs),← abs_mul,abs_of_pos (sq_pos_of_pos hs),
    mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos hs).ne',← hm,
    show x^2*r^2*angle x = numerator z*r^2 by rw [← to_angle hx hs' ht]; ring]
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_left hr₂ (pow_pos hx 10).le])

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
