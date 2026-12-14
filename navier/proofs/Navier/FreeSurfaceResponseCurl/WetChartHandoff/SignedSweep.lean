import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The signed sweep of a depth polynomial, including equal and reversed tops. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Real
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Exact average of a monomial between any two dimensionless column tops.
The finite sum is also well defined at equal depths. -/
def monomialAverage (n : ℕ) (r₀ r₁ : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), r₁ ^ i * r₀ ^ (n - i)) / (n + 1)

theorem swept_monomial (n : ℕ) (r₀ r₁ : ℝ) :
    (∫ r in r₀..r₁, r ^ n) = (r₁ - r₀) * monomialAverage n r₀ r₁ := by
  rw [integral_pow, monomialAverage, ← mul_div_assoc, mul_comm (r₁ - r₀)]
  have h := geom_sum₂_mul r₁ r₀ (n + 1)
  simp at h
  rw [h]

/-- Exact signed work for any polynomial kinetic density, before any
horizontal projection or quadrature. -/
theorem swept_polynomial (N : ℕ) (a : ℕ → ℝ) (r₀ r₁ : ℝ) :
    (∫ r in r₀..r₁, ∑ n ∈ Finset.range N, a n * r ^ n) =
      (r₁ - r₀) * ∑ n ∈ Finset.range N, a n * monomialAverage n r₀ r₁ := by
  have continuous (n : ℕ) : Continuous (fun r : ℝ => a n * r ^ n) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous n).intervalIntegrable _ _), Finset.mul_sum]
  simp_rw [intervalIntegral.integral_const_mul, swept_monomial]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact normalized time integration of an affine chart path, with either
orientation of the swept interval. -/
theorem affine_trace_exact (f : ℝ → ℝ) (r₀ r₁ : ℝ) :
    (∫ t in (0 : ℝ)..1, (r₁ - r₀) * f ((r₁ - r₀) * t + r₀)) =
      ∫ r in r₀..r₁, f r := by
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) f (r₁ - r₀) r₀
  rw [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at h
  exact h

theorem monomialAverage_comm (n : ℕ) (r₀ r₁ : ℝ) :
    monomialAverage n r₀ r₁ = monomialAverage n r₁ r₀ := by
  by_cases same : r₁ = r₀
  · rw [same]
  have forward := swept_monomial n r₀ r₁
  have backward := swept_monomial n r₁ r₀
  rw [intervalIntegral.integral_symm, forward, ← neg_mul, neg_sub] at backward
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm same)) backward

theorem monomialAverage_same (n : ℕ) (r : ℝ) : monomialAverage n r r = r ^ n := by
  have term (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : r ^ i * r ^ (n - i) = r ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]
  unfold monomialAverage
  rw [Finset.sum_congr rfl term]
  simp [nsmul_eq_mul, show (n + 1 : ℝ) ≠ 0 by positivity]

/-- An arbitrary finite depth polynomial has no unrepresented depth tail. -/
theorem swept_finite_polynomial (degrees : Finset ℕ) (a : ℕ → ℝ) (r₀ r₁ : ℝ) :
    (∫ r in r₀..r₁, ∑ n ∈ degrees, a n * r ^ n) =
      (r₁ - r₀) * ∑ n ∈ degrees, a n * monomialAverage n r₀ r₁ := by
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun n _ => by
      rw [intervalIntegral.integral_const_mul, swept_monomial]
      ring
  · intro n _
    exact (show Continuous (fun r : ℝ => a n * r ^ n) by fun_prop).intervalIntegrable _ _

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
