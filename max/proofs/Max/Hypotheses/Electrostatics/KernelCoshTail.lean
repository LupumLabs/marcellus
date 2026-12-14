import Max.Hypotheses.Electrostatics.KernelReflection

/-! # Reflection after a double zero

For a square vanishing at the outer sites, the quadratic term in
the reflected expansion has the favorable sign. Only the tail from
order four needs an absolute estimate.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Finset Real
set_option autoImplicit false
noncomputable section

/-- The scalar remainder after dropping the constant and quadratic terms. -/
def coshTail (z : ℝ) := cosh z - 1 - z^2/2

theorem cosh_tail_bound {ι : Type*} [Fintype ι] {c x : ι → ℝ} {E z : ℝ}
    (zero : ∑ i, c i = 0) (sign : ∑ i, c i * (x i)^2 ≤ 0)
    (bound : ∀ k : ℕ, |∑ i, c i * (x i)^(2*k)| ≤ z^(2*k) * E) :
    ∑ i, c i * cosh (x i) ≤ coshTail z * E := by
  let a (k : ℕ) := ∑ i, c i * (x i ^ (2*k) / (2*k).factorial)
  have sum : HasSum a (∑ i, c i * cosh (x i)) :=
    hasSum_sum fun i _ => (Real.hasSum_cosh (x i)).mul_left (c i)
  have rest := (hasSum_nat_add_iff' 2).mpr sum
  have major := (hasSum_nat_add_iff' 2).mpr ((Real.hasSum_cosh z).mul_right E)
  have h := rest.norm_le_of_bounded major (fun k => by
    simp only [a, ← mul_div_assoc, ← sum_div, div_mul_eq_mul_div]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*(k+2)).factorial)]
    exact div_le_div_of_nonneg_right (bound (k+2)) (by positivity))
  rw [Real.norm_eq_abs] at h
  replace h := (le_abs_self _).trans h
  have small : a 1 ≤ 0 := by
    simp only [a, ← mul_div_assoc, ← sum_div, mul_one]
    exact div_nonpos_of_nonpos_of_nonneg sign (by positivity)
  have nil : a 0 = 0 := by simp [a, zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, nil] at h
  norm_num [Nat.factorial] at h
  unfold coshTail
  linarith

private theorem tail_series (z : ℝ) :
    HasSum (fun k : ℕ => z^(2*(k+2)) / (2*(k+2)).factorial) (coshTail z) := by
  have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_cosh z)
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num [Nat.factorial] at h
  convert! h using 1
  unfold coshTail
  ring

theorem coshTail_lt_half {z : ℝ} (hz : 0 ≤ z) (le : z ≤ 7/4) :
    coshTail z < 1/2 := by
  have h := (tail_series z).norm_le_of_bounded (tail_series (7/4)) (fun k => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz le _) (by positivity))
  rw [Real.norm_eq_abs] at h
  refine ((le_abs_self _).trans h).trans_lt ?_
  have e : exp (7/4) ≤ (2.72:ℝ)^2 / (1 + 1/8)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ exp (7/4) * (exp (1/8))^2 := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = (exp 1)^2 := by rw [sq, ← exp_add, ← exp_add, sq, ← exp_add]; norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  have e' : exp (-(7/4)) ≤ (4/3 : ℝ) / (2.7:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ exp (-(7/4)) * (exp 1)^2 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = exp (1/4) := by rw [sq, ← exp_add, ← exp_add]; norm_num
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num)
  rw [coshTail, cosh_eq]
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
