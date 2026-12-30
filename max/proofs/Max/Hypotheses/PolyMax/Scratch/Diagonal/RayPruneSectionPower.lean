import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExpose

/-! # An inverse-cube remainder in the squared distance

On the sphere the squared distance to a source is affine. Expand
the inverse cube in this affine parameter. The estimates include
equal radii, without dividing by a radius difference.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPower

set_option autoImplicit false
noncomputable section

variable {a b h t : ℝ}

theorem reciprocal (hp : 0 < h) (ha : h ≤ a) (hb : h ≤ b) (k : ℕ) :
    |1/b^(k+1) - 1/a^(k+1)| ≤ (k+1:ℕ) * |b-a| / h^(k+2) := by
  have ap := hp.trans_le ha
  have bp := hp.trans_le hb
  have bound : |1/b - 1/a| ≤ |b-a| / h^2 := by
    rw [one_div,one_div,inv_sub_inv bp.ne' ap.ne',abs_div,abs_sub_comm a b,
      abs_of_pos (mul_pos bp ap)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by rw [sq]; exact mul_le_mul hb ha hp.le bp.le)
  have small : max |1/b| |1/a| ≤ 1/h := by
    rw [abs_of_pos (by positivity : (0:ℝ) < 1/b),abs_of_pos (by positivity : (0:ℝ) < 1/a)]
    exact max_le (one_div_le_one_div_of_le hp hb) (one_div_le_one_div_of_le hp ha)
  have high := abs_pow_sub_pow_le (1/b) (1/a) (k+1)
  rw [div_pow,div_pow,one_pow,Nat.add_sub_cancel] at high
  refine high.trans ((mul_le_mul (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) small k) (by positivity)
      (by positivity)).trans_eq ?_)
  rw [pow_add,div_pow,one_pow]
  ring

theorem identity (ap : 0 < a) (bp : 0 < b) (eq : a^2-b^2 = 2*t) :
    1/b^3 - 1/a^3 - 3/a^5*t =
      (b-a)^2 * (2*a^3 + 4*a^2*b + 6*a*b^2 + 3*b^3) / (2*a^5*b^3) := by
  rw [show t = (a^2-b^2)/2 by linarith only [eq]]
  field_simp
  ring

theorem remainder (hp : 0 < h) (ha : h ≤ a) (hb : h ≤ b) (eq : a^2-b^2 = 2*t) :
    |1/b^3 - 1/a^3 - 3/a^5*t| ≤ 12 * |b-a|^2 / h^5 := by
  have ap := hp.trans_le ha
  have bp := hp.trans_le hb
  have poly : 2*a^3 + 4*a^2*b + 6*a*b^2 + 3*b^3 ≤ 3*(a+b)^3 := by
    linarith only [show 0 ≤ a^3 by positivity,show 0 ≤ a^2*b by positivity,
      show 0 ≤ a*b^2 by positivity]
  have small : (a+b)*h ≤ 2*(a*b) := by
    linarith only [mul_le_mul_of_nonneg_left hb ap.le,mul_le_mul_of_nonneg_left ha bp.le]
  have terms : (2*a^3 + 4*a^2*b + 6*a*b^2 + 3*b^3)*h^5 ≤ 24*a^5*b^3 := by
    apply (mul_le_mul_of_nonneg_right poly (by positivity : 0 ≤ h^5)).trans
    calc
      _ = 3 * (((a+b)*h)^3*h^2) := by ring
      _ ≤ 3 * ((2*(a*b))^3*a^2) := by gcongr
      _ = _ := by ring
  rw [identity ap bp eq,abs_of_nonneg (by positivity),sq_abs,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left terms (sq_nonneg (b-a))]

theorem root (hp : 0 < h) (ha : h ≤ a) (hb : h ≤ b) (eq : a^2-b^2 = 2*t) :
    |b-a| ≤ |t| / h := by
  rw [le_div_iff₀ hp]
  have eq' : |b-a| * (a+b) = 2*|t| := by
    rw [abs_sub_comm b a,← abs_of_pos (by linarith : 0 < a+b),← abs_mul,
      show (a-b)*(a+b) = 2*t by linarith only [eq],abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [eq',mul_le_mul_of_nonneg_left
    (show 2*h ≤ a+b by linarith) (abs_nonneg (b-a))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPower
