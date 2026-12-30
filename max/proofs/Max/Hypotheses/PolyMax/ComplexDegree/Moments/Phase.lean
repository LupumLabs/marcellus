import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A phase budget for complex products -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

set_option autoImplicit false
noncomputable section

open Finset
open scoped Real

variable {ι : Type*} {s : Finset ι} {f : ι → ℂ}

private theorem arg_bound {z : ℂ} (pos : 0 < z.re) :
    |z.arg| * z.re ≤ |z.im| := by
  have ht := Real.le_tan (abs_nonneg _) (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos))
  have ht' : |z.arg| ≤ |Real.tan z.arg| := by
    rcases le_total 0 z.arg with h|h
    · rw [abs_of_nonneg h] at ht ⊢
      exact ht.trans (le_abs_self _)
    · rw [abs_of_nonpos h,Real.tan_neg] at ht
      rw [abs_of_nonpos h]
      exact ht.trans (neg_le_abs _)
  rwa [Complex.tan_arg,abs_div,abs_of_pos pos,le_div_iff₀ pos] at ht'

/-- The real part is nonnegative if the total phase stays within a quarter turn. -/
theorem re_prod_of_phase (phase : |∑ i ∈ s, (f i).arg| ≤ π/2) :
    0 ≤ (∏ i ∈ s, f i).re := by
  have polar (i) (_ : i ∈ s) := (Complex.norm_mul_exp_arg_mul_I (f i)).symm
  rw [prod_congr rfl polar,prod_mul_distrib,← Complex.exp_sum,← sum_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_prod,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.exp_re]
  simp only [Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,Real.exp_zero,one_mul]
  exact mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp phase))

/-- A single uniform lower margin on the real parts controls the sum of the phases.
Equality and zero factors are allowed. -/
theorem re_prod_of_margin
    (margin : ∀ i ∈ s, ∑ j ∈ s, |(f j).im| ≤ π/2 * (f i).re) :
    0 ≤ (∏ i ∈ s, f i).re := by
  let B := ∑ j ∈ s, |(f j).im|
  have nn : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have pi : 0 < π/2 := by positivity
  by_cases zero : B = 0
  · have real (i) (hi : i ∈ s) : f i = ((f i).re : ℂ) := by
      have le : |(f i).im| ≤ B := single_le_sum (fun j _ => abs_nonneg (f j).im) hi
      exact Complex.ext rfl (abs_nonpos_iff.mp (le.trans_eq zero))
    rw [prod_congr rfl real,← Complex.ofReal_prod,Complex.ofReal_re]
    exact prod_nonneg fun i hi => nonneg_of_mul_nonneg_right (nn.trans (margin i hi)) pi
  have pos := nn.lt_of_ne (Ne.symm zero)
  apply re_prod_of_phase
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (∑ j ∈ s, |(f j).arg|) * B :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) nn
    _ ≤ π/2 * ∑ j ∈ s, |(f j).im| := by
      rw [sum_mul,mul_sum]
      refine sum_le_sum fun i hi => ?_
      have positive := pos.trans_le (margin i hi)
      have hr := pos_of_mul_pos_right positive pi.le
      calc
        _ ≤ |(f i).arg| * (π/2 * (f i).re) :=
          mul_le_mul_of_nonneg_left (margin i hi) (abs_nonneg _)
        _ = π/2 * (|(f i).arg| * (f i).re) := mul_left_comm ..
        _ ≤ _ := mul_le_mul_of_nonneg_left (arg_bound hr) pi.le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
