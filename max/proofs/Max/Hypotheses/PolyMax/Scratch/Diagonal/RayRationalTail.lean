import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSeries

/-! # First derivative accuracy on the whole normalized interval

All normalized squared distance defects used below lie in (0,24/25].
Both the value and derivative of the divided tail decay exponentially
even though the defect may be arbitrarily close to zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalTail

open RayRationalSeries Conditioned.InvCube
set_option autoImplicit false
noncomputable section

variable {x : ℝ}

def fee (N : ℕ) := (N+3:ℝ)^2 * (31/32:ℝ)^N

theorem positive (N : ℕ) : 0 < fee N := by unfold fee; positivity

theorem coefficient (N : ℕ) : coeff N ≤ N+1 := by
  induction N with
  | zero => simp [coeff]
  | succ N ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (N+1:ℝ) by positivity)
    rw [recurrence,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ (N+3/2:ℝ) by positivity)]

theorem boundary (N : ℕ) (p : 0 < x) (h : x ≤ 24/25) :
    |last (N+1) x| ≤ fee N * x := by
  have c := coeff_pos (N+1)
  rw [last,abs_of_pos (by positivity),pow_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p.le
  rw [fee,sq]
  refine mul_le_mul (mul_le_mul ?_ ?_ c.le (by positivity))
    (pow_le_pow_left₀ p.le (show x ≤ 31/32 by linarith) _) (by positivity) (by positivity)
  · push_cast; linarith
  · have low := coefficient (N+1)
    push_cast at low
    linarith

theorem tail (N : ℕ) (p : 0 < x) (h : x ≤ 24/25) :
    |residual (N+1) x| ≤ 16384 * fee N * x^2 := by
  have r : x / (255/256) ≤ 31/32 := by linarith
  have le := tail_bound (N+1+1) p.le (by norm_num : (0:ℝ) ≤ 255/256) (by norm_num)
    (by positivity : 0 ≤ x/(255/256)) (by linarith) (by linarith)
  have e : value (255/256) = 4096 := by
    have eq : Real.sqrt (1-255/256) = 1/16 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [value,eq]
    norm_num
  rw [e,pow_succ,pow_succ] at le
  have pay : (x/(255/256))^N ≤ fee N := (pow_le_pow_left₀ (by positivity) r N).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith : (1:ℝ) ≤ N+3)))
  apply le.trans
  have q := mul_le_mul_of_nonneg_right pay (sq_nonneg x)
  linarith only [q,mul_nonneg (positive N).le (sq_nonneg x)]

theorem bound (N : ℕ) (p : 0 < x) (h : x ≤ 24/25) :
    |divided (N+1) x| ≤ 2^21 * fee N ∧
      |deriv (divided (N+1)) x| ≤ 2^21 * fee N := by
  have low := positive N
  have t := tail N p h
  have l := boundary N p h
  have small : x < 1 := by linarith
  have x2 := mul_le_of_le_one_right p.le small.le
  constructor
  · rw [divided,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith only [t,mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith) low.le,
      mul_nonneg low.le p.le]
  have part : |3/2*residual (N+1) x + last (N+1) x| ≤ 24577 * fee N * x := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    linarith only [t,l,mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith) low.le]
  have high : |(3/2*residual (N+1) x + last (N+1) x) / (1-x)| ≤ 614425 * fee N * x := by
    rw [abs_div,abs_of_pos (sub_pos.mpr small),div_le_iff₀ (sub_pos.mpr small)]
    linarith only [part,mul_le_mul_of_nonneg_left h (mul_nonneg low.le p.le)]
  rw [(rate (N+1) p small).deriv,abs_div,abs_of_pos (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos p]
  linarith only [t,mul_le_mul_of_nonneg_right high p.le,mul_nonneg low.le (sq_nonneg x)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalTail
