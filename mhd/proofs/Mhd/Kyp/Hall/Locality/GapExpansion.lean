import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic correction to the inverse squared gap

Take the imaginary part of the degree-six exponential polynomial.
Keeping the seventh-order error gives a fourth-order absolute error
after inverting the squared sine.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real

private theorem sine_error {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    |sin x - (x - x^3/6 + x^5/120)| ≤ x^7/4410 := by
  have hn : ‖(x:ℂ)*Complex.I‖ = x := by simp [abs_of_pos hx]
  have h := (Complex.abs_im_le_norm _).trans
    (Complex.exp_bound (hn.trans_le hu) (by decide : 0 < 7))
  rw [hn,Complex.sub_im,Complex.exp_ofReal_mul_I_im] at h
  have he : (∑ j ∈ Finset.range 7, ((x:ℂ)*Complex.I)^j / j.factorial).im =
      x - x^3/6 + x^5/120 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Complex.add_im,
      Complex.div_natCast_im,pow_succ,Complex.mul_im,Complex.mul_re]
    norm_num [Nat.factorial]
    ring
  rw [he] at h
  norm_num [Nat.factorial] at h
  linarith only [h]

theorem inverse_gap_bounds {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    let p := 1/x^2 + 1/3 + x^2/15
    p - x^4/16 ≤ 1/sin x^2 ∧ 1/sin x^2 ≤ p + x^4/16 := by
  have hs : 0 < sin x := sin_pos_of_pos_of_le_two hx (by linarith)
  have mono (k : ℕ) : x^k*x^2 ≤ x^k :=
    mul_le_of_le_one_right (pow_nonneg hx.le k) (by simpa using pow_le_pow_left₀ hx.le hu 2)
  obtain ⟨lo,hi⟩ := abs_le.mp (sine_error hx hu)
  have hp : 0 ≤ x - x^3/6 + x^5/120 - x^7/4410 := by
    linarith only [mono 1,mono 3,mono 5,pow_pos hx 7]
  have hl := pow_le_pow_left₀ hp (show x - x^3/6 + x^5/120 - x^7/4410 ≤ sin x by
    linarith only [lo]) 2
  have hh := pow_le_pow_left₀ hs.le (show sin x ≤ x - x^3/6 + x^5/120 + x^7/4410 by
    linarith only [hi]) 2
  have hq : 0 ≤ 1+x^2/3+x^4/15-x^6/16 := by
    linarith only [pow_le_pow_left₀ hx.le hu 6,sq_nonneg x,pow_pos hx 4]
  dsimp only
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
    have h := mul_le_mul_of_nonneg_left hh hq
    field_simp
    linarith only [h,mono 8,mono 10,mono 12,mono 14,mono 16,mono 18,pow_pos hx 20]
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
    have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+x^2/3+x^4/15+x^6/16 by positivity)
    field_simp
    linarith only [h,mono 8,mono 10,mono 12,mono 14,mono 16,mono 18,pow_pos hx 20]

end
end Mhd.Kyp.Hall.Model.Cycle
