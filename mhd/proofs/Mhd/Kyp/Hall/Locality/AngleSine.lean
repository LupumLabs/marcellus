import Mhd.Kyp.Hall.Locality.AnglePolynomial

/-!
# Error from truncating the sine series

Use the imaginary part of the exponential polynomial through degree
ten. The eleventh-order remainder costs at most `z^10/8` in the ratio
`sin x / x`, where `z = x / √21`.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle
noncomputable section

open Real

private theorem sine_error {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    |sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880)| ≤ x^11/33000000 := by
  have hn : ‖(x:ℂ)*Complex.I‖ = x := by simp [abs_of_pos hx]
  have h := (Complex.abs_im_le_norm _).trans
    (Complex.exp_bound (hn.trans_le hu) (by decide : 0 < 11))
  rw [hn,Complex.sub_im,Complex.exp_ofReal_mul_I_im] at h
  have he : (∑ j ∈ Finset.range 11, ((x:ℂ)*Complex.I)^j / j.factorial).im =
      x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Complex.add_im,
      Complex.div_natCast_im,pow_succ,Complex.mul_im,Complex.mul_re]
    norm_num [Nat.factorial]
    ring
  rw [he] at h
  norm_num [Nat.factorial] at h
  linarith only [h,pow_pos hx 11]

theorem sinc_error {x z : ℝ} (hx : 0 < x) (hu : x ≤ 1) (h : x^2 = 21*z^2) :
    |sin x/x - sinc z| ≤ z^10/8 := by
  have he : x*sinc z = x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 := by
    unfold sinc
    linarith only [congrArg (x * ·) h,congrArg (fun a => x*a^2) h,
      congrArg (fun a => x*a^3) h,congrArg (fun a => x*a^4) h]
  apply le_of_mul_le_mul_left _ hx
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,mul_sub,mul_div_cancel₀ _ hx.ne',he]
  exact (sine_error hx hu).trans (by
    linarith only [congrArg (fun a => x*a^5) h,pow_pos hx 11])

theorem power_error {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : |a-b| ≤ d) (n : ℕ) : |a^n-b^n| ≤ d*n := by
  apply (abs_pow_sub_pow_le a b n).trans
  apply le_trans (mul_le_of_le_one_right (by positivity) _)
  · exact mul_le_mul_of_nonneg_right h (by positivity)
  · exact pow_le_one₀ (by positivity) (max_le ha hb)

private theorem jet_error {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : |a-b| ≤ d) : |jet a-jet b| ≤ 50000*d := by
  have e (n : ℕ) := abs_le.mp (power_error ha hb h n)
  have h₂ := e 2
  have h₄ := e 4
  have h₅ := e 5
  have h₆ := e 6
  have h₇ := e 7
  have h₈ := e 8
  have h₉ := e 9
  norm_num at h₂ h₄ h₅ h₆ h₇ h₈ h₉
  unfold jet
  apply abs_le.mpr
  constructor <;> linarith only [h₂,h₄,h₅,h₆,h₇,h₈,h₉,(abs_nonneg _).trans h]

theorem ratio_error {r z : ℝ} (hz : 0 < z) (hu : z ≤ 1/8)
    (hr : |r| ≤ 1) (he : |r-sinc z| ≤ z^10/8) :
    |jet (z*r)-(numerator z)^2*r^4| ≤ 32000*z^10 := by
  obtain ⟨hs,hs'⟩ := sinc_bounds hz hu
  have ha : |sinc z| ≤ 1 := by rwa [abs_of_nonneg hs]
  have hz' : z ≤ 1 := by linarith
  have h (a : ℝ) (hb : |a| ≤ 1) : |z*a| ≤ 1 := by
    rw [abs_mul,abs_of_pos hz]
    exact mul_le_one₀ hz' (abs_nonneg _) hb
  have hj := jet_error (h r hr) (h _ ha) (show |z*r-z*sinc z| ≤ z^10/8 by
    rw [← mul_sub,abs_mul,abs_of_pos hz]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans he)
  have hq : (numerator z)^2 ≤ 4 := by
    obtain ⟨ha,hb⟩ := numerator_bounds hz hu
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ numerator z) hb 2]
  have hd := mul_le_mul_of_nonneg_left (power_error hr ha he 4) (sq_nonneg (numerator z))
  rw [← abs_of_nonneg (sq_nonneg (numerator z)),← abs_mul,
    abs_of_nonneg (sq_nonneg (numerator z))] at hd
  have hp := polynomial_bound hz hu
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hj,abs_le.mp hd,abs_le.mp hp,
    mul_le_mul_of_nonneg_right hq (pow_pos hz 10).le,pow_pos hz 10]

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Angle
