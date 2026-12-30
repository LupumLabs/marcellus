import Max.Hypotheses.PolyMax.Axial.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Sign.Basic

/-! # Signed reciprocal powers on a punctured line -/

namespace Max.Hypotheses.PolyMax.Axial

open Finset Filter Topology SignType

set_option autoImplicit false
noncomputable section

/-- The value at zero is immaterial. Poles are excluded throughout. -/
def kernel (m : ℕ) (x : ℝ) := (sign x : ℝ) / x ^ m

theorem kernel_mul (m : ℕ) (x y : ℝ) :
    kernel m (x * y) = kernel m x * kernel m y := by
  rw [kernel, kernel, kernel, sign_mul, SignType.coe_mul, mul_pow, div_mul_div_comm]

theorem kernel_ne_zero (m : ℕ) {x : ℝ} (hx : x ≠ 0) : kernel m x ≠ 0 := by
  refine div_ne_zero ?_ (pow_ne_zero _ hx)
  rcases hx.lt_or_gt with h | h <;> simp [h]

theorem kernel_of_even {m : ℕ} (even : Even m) (x : ℝ) :
    kernel m x = x / |x| ^ (m + 1) := by
  by_cases hx : x = 0
  · simp [kernel, hx]
  rw [kernel, pow_succ, even.pow_abs]
  exact (div_eq_div_iff (pow_ne_zero _ hx)
    (mul_ne_zero (pow_ne_zero _ hx) (abs_ne_zero.mpr hx))).mpr
      (by rw [mul_comm (x ^ m), ← mul_assoc, sign_mul_abs])

theorem kernel_inj {m : ℕ} (hm : 0 < m) (even : Even m)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (eq : kernel m x = kernel m y) : x = y := by
  have abs_val (z : ℝ) (hz : z ≠ 0) : |kernel m z| = 1 / |z| ^ m := by
    rw [kernel_of_even even, abs_div, abs_pow, abs_abs, pow_succ]
    field_simp
  have e := congrArg abs eq
  rw [abs_val x hx, abs_val y hy, one_div, one_div, inv_inj,
    pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hm.ne'] at e
  rw [kernel_of_even even, kernel_of_even even, e] at eq
  exact (div_left_inj' (pow_ne_zero _ (abs_ne_zero.mpr hy))).mp eq

private theorem local_kernel (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    kernel m =ᶠ[𝓝 x] fun y => (sign x : ℝ) / y ^ m := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [kernel, h, show y < 0 from hy]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [kernel, h, show 0 < y from hy]

theorem analytic_kernel (m : ℕ) {x : ℝ} (hx : x ≠ 0) : AnalyticAt ℝ (kernel m) x := by
  rw [analyticAt_congr (local_kernel m hx)]
  exact analyticAt_const.div (analyticAt_id.pow m) (pow_ne_zero m hx)

theorem deriv_kernel {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (kernel m) (-(m : ℝ) * kernel (m+1) x) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine HasDerivAt.congr_of_eventuallyEq ?_ (local_kernel _ hx)
  convert! (hasDerivAt_const x (sign x : ℝ)).div (hasDerivAt_pow (k+1) x)
    (pow_ne_zero _ hx) using 1
  simp only [kernel, Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ} {x : ℝ}

/-- Extend the family over a finite subset of the index type for easy pole removal. -/
def reciprocalSum (I : Finset ι) (a c : ι → ℝ) (m : ℕ) (x : ℝ) :=
  ∑ i ∈ I, c i * kernel m (x - a i)

theorem analytic_sum (away : ∀ i ∈ I, x ≠ a i) (c : ι → ℝ) (m : ℕ) :
    AnalyticAt ℝ (reciprocalSum I a c m) x := by
  refine analyticAt_fun_sum I (f := fun i y => c i * kernel m (y - a i)) fun i hi => ?_
  exact analyticAt_const.mul ((analytic_kernel m (sub_ne_zero.mpr (away i hi))).comp
    (f := fun y => y - a i) (analyticAt_id.sub analyticAt_const))

theorem deriv_sum (hm : 0 < m) (away : ∀ i ∈ I, x ≠ a i) (c : ι → ℝ) :
    HasDerivAt (reciprocalSum I a c m)
      (reciprocalSum I a (fun i => c i * -(m : ℝ)) (m+1) x) x := by
  refine HasDerivAt.fun_sum (A := fun i y => c i * kernel m (y - a i))
    (A' := fun i => c i * -(m : ℝ) * kernel (m+1) (x - a i)) (u := I) fun i hi => ?_
  have d := (deriv_kernel hm (sub_ne_zero.mpr (away i hi))).comp x
    ((hasDerivAt_id' x).sub_const (a i))
  simpa only [Function.comp_def, mul_one, mul_assoc] using d.const_mul (c i)

end
end Max.Hypotheses.PolyMax.Axial
