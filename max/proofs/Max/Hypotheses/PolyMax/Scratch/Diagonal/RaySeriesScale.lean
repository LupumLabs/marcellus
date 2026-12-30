import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesVerify

/-! # All positive moments fit the earlier unsigned scale

At long range the distance defect has one extra power of decay.
The bound is uniform over the exponent. It uses the actual shared
height, including ties of nearest sites and coordinate directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesScale

open RayRationalFrame RayRationalSource RaySeriesFrame RaySeriesPower Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {f : Chart n}

theorem axis (x y : Space) (k : Fin 3) : |(x-y) k| ≤ dist x y := by
  rw [dist_eq_norm,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem slack (h : Fits p f x) (j : Fin n) :
    lengthAt p f j x - dist x (p j) ≤ 5 * height p f x := by
  rw [lengthAt]
  linarith only [dist_triangle_left (p f.1) (p j) x,h.upper]

theorem shrink (h : Fits p f x) (j : Fin n) :
    lengthAt p f j x * defect p f j x ≤ 10 * height p f x := by
  have lo := length_pos h.pos j
  have small := (bound h j).1.le
  have high : lengthAt p f j x + dist x (p j) ≤ 2 * lengthAt p f j x := by linarith
  have cap := mul_le_mul (slack h j) high (by positivity) (mul_nonneg (by norm_num) h.pos.le)
  rw [defect]
  field_simp
  linarith only [cap]

theorem power (h : Fits p f x) (j : Fin n) (k : ℕ) :
    |defect p f j x ^ (k+1)| ≤ defect p f j x := by
  have u := inside h j
  rw [abs_of_pos (pow_pos u.1 _),pow_succ]
  exact mul_le_of_le_one_left u.1.le (pow_le_one₀ u.1.le (u.2.trans (by norm_num)))

theorem single (q : Fin n → ℝ) (h : Fits p f x) (r : Row n) (j : Fin n) :
    |factor p q f r.1 j x * defect p f j x ^ (r.2.val+1)| ≤ 10 * amount p q f j x := by
  have small := (axis x (p j) r.1).trans (bound h j).1.le
  have lo := length_pos h.pos j
  rw [abs_mul,factor,abs_div,abs_mul,abs_of_pos (pow_pos lo 3),amount,div_mul_eq_mul_div,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc,mul_left_comm (10:ℝ)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul small (power h j _) (abs_nonneg _) lo.le).trans
    (shrink h j)) (abs_nonneg _)

theorem bound (q : Fin n → ℝ) (h : Fits p f x) (r : Row n) :
    |moment p q f r x| ≤ 10 * RayRationalField.normalizer p q f x := by
  rw [moment,term,RayRationalField.normalizer,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => single q h r j)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesScale
