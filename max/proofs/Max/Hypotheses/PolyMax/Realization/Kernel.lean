import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A joint expansion of the Coulomb kernel and its primitive

The same polynomial supplies the kernel approximation and its latitude
integral. Factoring the exact remainders keeps both smooth at scale zero.
-/

namespace Max.Hypotheses.PolyMax.Realization.Kernel

open Filter Topology Polynomial Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

def primitive (d : ℕ) : ℝ[X] :=
  ∑ i ∈ range (d+1), C (Ring.choose (1 / 2 : ℝ) i) * X ^ i

theorem degree (d : ℕ) : (primitive d).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

def tail (d : ℕ) : ℝ → ℝ :=
  (Function.swap dslope 0)^[d] (fun y : ℝ => (1+y) ^ (1 / 2 : ℝ))

theorem analytic (d : ℕ) : AnalyticAt ℝ (tail d) 0 :=
  ⟨_, Real.one_add_rpow_hasFPowerSeriesAt_zero.has_fpower_series_iterate_dslope_fslope d⟩

private theorem constant (d : ℕ) : tail d 0 = Ring.choose (1 / 2 : ℝ) d := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := 1/2)
    |>.has_fpower_series_iterate_dslope_fslope d).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope,
    zero_add, binomialSeries, FormalMultilinearSeries.coeff_ofScalars] at h
  exact h.symm

private theorem nonzero (d : ℕ) : tail d 0 ≠ 0 := by
  have h : (descPochhammer ℤ d).smeval (1/2 : ℝ) ≠ 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have ne : (1/2 : ℝ) - d ≠ 0 := by
        cases d with
        | zero => norm_num
        | succ n => push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa [descPochhammer_succ_right, smeval_mul, smeval_natCast] using mul_ne_zero ih ne
  rw [constant]
  rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul] at h
  exact right_ne_zero_of_mul h

private theorem step (d : ℕ) (y : ℝ) :
    tail d y = Ring.choose (1/2 : ℝ) d + y * tail (d+1) y := by
  have h := sub_smul_dslope (tail d) 0 y
  rw [sub_zero, smul_eq_mul, constant] at h
  rw [show tail (d+1) = dslope (tail d) 0 by rw [tail, Function.iterate_succ_apply']; rfl, h]
  ring

theorem expansion (d : ℕ) (y : ℝ) :
    Real.sqrt (1+y) = (primitive d).eval y + y^(d+1) * tail (d+1) y := by
  rw [Real.sqrt_eq_rpow]
  induction d with
  | zero =>
    change tail 0 y = _
    rw [step]
    simp [primitive]
  | succ d ih =>
    rw [ih, step (d+1), primitive, primitive, sum_range_succ _ (d+1)]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring

def residual (d : ℕ) (y : ℝ) :=
  2 * ((d+1 : ℝ) * tail (d+1) y + y * deriv (tail (d+1)) y)

theorem analytic_residual (d : ℕ) : AnalyticAt ℝ (residual d) 0 :=
  analyticAt_const.mul ((analyticAt_const.mul (analytic _)).add
    (analyticAt_id.mul (analytic _).deriv))

theorem residual_ne (d : ℕ) : residual d 0 ≠ 0 := by
  simp only [residual, zero_mul, add_zero]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (by positivity) (nonzero _))

theorem reciprocal (d : ℕ) : ∀ᶠ y in 𝓝 (0 : ℝ),
    (Real.sqrt (1+y))⁻¹ =
      2 * (derivative (primitive d)).eval y + y^d * residual d y := by
  filter_upwards [(analytic (d+1)).eventually_analyticAt,
    (show ContinuousAt (fun y : ℝ => 1 + y) 0 by fun_prop).eventually_ne (y := 0) (by norm_num)]
    with y h hy
  have lhs := ((hasDerivAt_id' y).const_add 1).sqrt hy
  have rhs := ((primitive d).hasDerivAt y).add
    (((hasDerivAt_id' y).pow (d+1)).mul h.differentiableAt.hasDerivAt)
  have eq := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall (expansion d)))
  simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, mul_one, one_div,
    mul_inv_rev] at eq
  rw [pow_succ y d] at eq
  rw [residual]
  linear_combination 2 * eq

end
end Max.Hypotheses.PolyMax.Realization.Kernel
