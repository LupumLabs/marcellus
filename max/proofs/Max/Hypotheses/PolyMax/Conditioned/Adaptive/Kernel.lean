import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Basic
import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # One inverse-cube approximant for every deep gap

Expand about one rather than an endpoint. With m terms, the relative
error vanishes to order m in the gap parameter. One power is retained
as a factor of the normalized distance discrepancy.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Adaptive

open Polynomial Finset InvCube

set_option autoImplicit false
noncomputable section

def order (L : ℕ) := 4*L+5

def series (m : ℕ) : ℝ[X] := ∑ j ∈ range m, C (coeff j) * (1 - X)^j

theorem degree_series (m : ℕ) : (series m).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have le : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left j le).trans (by simpa using (mem_range.mp hj).le)

variable {L k : ℕ} {a z d r : ℝ}

private theorem decay (nonneg : 0 ≤ a) (small : a ≤ cutoff)
    (bits : (2:ℝ)^k * (a / 2)^L ≤ 2) :
    (128*a)^(4*L+4) * 2^(2*k+2*order L+48) ≤ 1 := by
  have first : (128*a)^4 * 2^8 ≤ (a/2)^2 := by
    have le := pow_le_pow_left₀ nonneg small 2
    norm_num [cutoff] at le
    nlinarith only [mul_le_mul_of_nonneg_left le (sq_nonneg a),sq_nonneg a]
  have last : (128*a)^4 * 2^60 ≤ 1 := by
    have le := pow_le_pow_left₀ nonneg small 4
    norm_num [cutoff] at le
    linarith only [le]
  have mid : ((128*a)^4 * 2^8)^L * ((2:ℝ)^k)^2 ≤ 2^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) first L)
      (sq_nonneg ((2:ℝ)^k))).trans ?_
    rw [← pow_mul,Nat.mul_comm 2, pow_mul,← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (by positivity) bits _
  have all := mul_le_mul mid last (by positivity) (by norm_num)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^2 by norm_num)
  convert all using 1
  · unfold order
    rw [mul_pow ((128*a)^4) _ L,← pow_mul (128*a),← pow_mul (2:ℝ) 8 L]
    ring
  · ring

private theorem relative (L : ℕ) (low : 0 < z) (high : z ≤ 12)
    (small : a ≤ cutoff) (near : |1-z| ≤ 64*a) :
    |(Real.sqrt z)^3 * (series (order L)).eval z - 1| ≤
      1024 * (128*a)^(4*L+4) * |1-z| := by
  have upper : (Real.sqrt z)^3 ≤ 64 := by
    have h : Real.sqrt z ≤ 4 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 3).trans (by norm_num)
  have bound : value (1/2) ≤ 8 := by
    have h : (1:ℝ)/2 ≤ Real.sqrt (1 - 1/2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [value,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) h 3]
  have hr : 2 * |1-z| ≤ 1 := by
    norm_num [cutoff] at small
    linarith
  have tail := tail_bound_abs (order L) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by positivity) hr (by linarith : |1-z| ≤ 2 * |1-z| * (1/2))
  have eq : (series (order L)).eval z = truncation (order L) (1-z) := by
    simp only [series,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_sub,eval_one,eval_X,truncation]
  have inv : (Real.sqrt z)^3 * value (1-z) = 1 := by
    rw [value,sub_sub_cancel,one_div,mul_inv_cancel₀ (by positivity)]
  have id : |(Real.sqrt z)^3 * (series (order L)).eval z - 1| =
      (Real.sqrt z)^3 * |value (1-z) - truncation (order L) (1-z)| := by
    rw [eq,abs_sub_comm,← abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt z)^3),← abs_mul,
      mul_sub,inv,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt z)^3)]
  rw [id]
  refine (mul_le_mul upper (tail.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (abs_nonneg _) (by norm_num)).trans ?_
  rw [show order L = 4*L+4+1 by rfl,pow_succ]
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |1-z|)
    (show 2 * |1-z| ≤ 128*a by linarith) (4*L+4)
  linarith only [mul_le_mul_of_nonneg_right pow (abs_nonneg (1-z))]

/-- A single polynomial for all root-specific precision certificates. -/
theorem scalar (low : 0 < z) (high : z ≤ 12) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (nonneg : 0 ≤ a) (small : a ≤ cutoff) (bits : (2:ℝ)^k * (a / 2)^L ≤ 2)
    (near : |1-z| ≤ 64*a) (extra : |1-z| * d ≤ 64*r) :
    |(Real.sqrt z)^3 * (series (order L)).eval z - 1| * d ≤ r / 2^(2*k+2*order L+32) := by
  refine (mul_le_mul_of_nonneg_right (relative L low high small near) hd).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left extra (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = r * ((128*a)^(4*L+4) * 2^(2*k+2*order L+48)) := by ring
    _ ≤ _ := mul_le_of_le_one_right hr (decay nonneg small bits)

end
end Max.Hypotheses.PolyMax.Conditioned.Adaptive
