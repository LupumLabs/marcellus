import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDegree
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSubexp

/-! # Pay a geometric shortening from the existing K306 majorant

At any drop from n to at most 3n/4 there are at least 24 bits
of room. Use 23 for the multiplicative loss and leave the other
half of the budget for additive errors.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRise

open Challenge Filter JointPolynomialPrice JointMixedDyadic
set_option autoImplicit false
noncomputable section

variable {n m t h a A B C D L w : ℕ}

theorem nn (n h : ℕ) : 0 ≤ major n h := by unfold major weight; positivity

theorem interval (ht : 0 < t) (a : t ≤ m) (b : m ≤ n) :
    Real.exp (((m-t:ℕ):ℝ)*(rate/(n:ℝ))) * weight t ≤ weight m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases a.eq_or_lt with rfl|lt
    · simp
    have low : 0 < m+1 := by omega
    have dp : depth (m+1) ≤ n := (lengths low).1.trans (by exact_mod_cast b)
    have e := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left rate_pos.le (pos _) dp)
    rw [Nat.succ_sub (by omega : t ≤ m),Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc,
      mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (Real.exp_pos _).le).trans
    have high := rise (show 2 ≤ m+1 by omega)
    rw [Nat.succ_sub_one] at high
    have hw : 0 ≤ weight m := mul_nonneg (pow_nonneg (pos m).le _) (Real.exp_pos _).le
    have lower := mul_le_mul_of_nonneg_right e hw
    exact lower.trans high

theorem quarter (ht : 0 < t) (drop : 4*t ≤ 3*n) (h : ℕ) :
    (2:ℝ)^24*major t h ≤ major n h := by
  have le : t ≤ n := by omega
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have len : (n:ℝ) ≤ 4*((n-t:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n-t) by omega)
  have exp : (2:ℝ)^24 ≤ Real.exp (((n-t:ℕ):ℝ)*(rate/(n:ℝ))) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,Real.exp_le_exp,
      ← mul_div_assoc,le_div_iff₀ hn]
    have cmp := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hn.le
    unfold rate
    push_cast
    linarith only [cmp,hn,len]
  rw [major,major,mul_left_comm]
  have inc : (t:ℝ)^h ≤ (n:ℝ)^h :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _
  exact mul_le_mul inc ((mul_le_mul_of_nonneg_right exp (by unfold weight; positivity)).trans
    (interval ht le le_rfl)) (by unfold weight; positivity) (by positivity)

theorem shrink {f : ℕ → ℕ} (ht : 0 < t) (drop : 4*t ≤ 3*n) (h : ℕ)
    (room : L*f t ≤ 2^23*f n) :
    2*(L:ℝ)*(f t*major t h) ≤ f n*major n h := by
  have low : 2*(L:ℝ)*f t ≤ f n*(2:ℝ)^24 := by
    have v : (L:ℝ)*f t ≤ (2:ℝ)^23*f n := by exact_mod_cast room
    linarith only [v]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right low (nn t h)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (quarter ht drop h) (by positivity))

theorem poly (hn : 0 < n) (le : a ≤ h+100) (fee : 2*B*2^100 ≤ w) :
    2*(B:ℝ)*(n:ℝ)^a ≤ w*major n h := by
  have fit := (pow_le_pow_right₀
    (show (1:ℝ) ≤ n by exact_mod_cast hn) le).trans (lower hn h)
  rw [mul_assoc 2]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fit
    (Nat.cast_nonneg B)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fee) (nn ..)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRise
