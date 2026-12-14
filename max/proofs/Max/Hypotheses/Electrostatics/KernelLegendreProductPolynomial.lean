import Max.Hypotheses.Electrostatics.KernelCircleBasic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Polynomiality of longitude averages

A half turn kills odd powers of the cosine in the binomial expansion.
Each surviving power of the latitude radius therefore contributes a
polynomial of the same degree.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial

theorem shift_cos (f : ℝ → ℝ) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, f (Real.cos (φ + θ))) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, f (Real.cos φ) := by
  have per : Function.Periodic (fun φ => f (Real.cos φ)) (2 * Real.pi) :=
    fun φ => congrArg f (Real.cos_periodic φ)
  rw [intervalIntegral.integral_comp_add_right (fun φ => f (Real.cos φ)),
    zero_add, add_comm _ θ, per.intervalIntegral_add_eq θ 0, zero_add]

private theorem odd_cos {j : ℕ} (hj : Odd j) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, Real.cos φ ^ j) = 0 := by
  have h := shift_cos (fun x => x ^ j) Real.pi
  simp only [Real.cos_add_pi, hj.neg_pow, intervalIntegral.integral_neg] at h
  linarith

private theorem radius_term (j : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ j ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Real.sqrt (1 - t^2) ^ j * (∫ φ in (0 : ℝ)..2 * Real.pi, Real.cos φ ^ j) = q.eval t := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | odd
  · refine ⟨C (∫ φ in (0 : ℝ)..2 * Real.pi, Real.cos φ ^ (m+m)) * (1 - X^2)^m,
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_), fun t ht => ?_⟩
    · have h : (1 - X^2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (by simp)
      simpa only [mul_two] using Nat.mul_le_mul_left m h
    · rw [← two_mul, pow_mul, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, mul_comm]
  · exact ⟨0, by simp, fun t _ => by simp [odd_cos odd]⟩

private theorem average_power (c : ℝ) (k : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..2 * Real.pi, dot c t φ ^ k) = q.eval t := by
  choose q dq eq using radius_term
  let term (i : ℕ) := C (c^i * Real.sqrt (1-c^2)^(k-i) * (k.choose i : ℝ)) *
    (X^i * q (k-i))
  refine ⟨∑ i ∈ Finset.range (k+1), term i, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    have h := Finset.mem_range.mp hi
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := dq (k-i)
    omega
  · intro t ht
    simp only [dot, add_pow, eval_finsetSum]
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
      (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_pow, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      term, eval_mul, eval_C, eval_X_pow, ← eq _ t ht]
    ring

/-- Averaging the dot product polynomial preserves the degree bound. -/
theorem average_polynomial (c : ℝ) (p : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..2 * Real.pi, p.eval (dot c t φ)) / (2 * Real.pi) = q.eval t := by
  choose q dq eq using average_power c
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i / (2 * Real.pi)) * q i,
    natDegree_sum_le_of_forall_le _ _ (fun i hi => (natDegree_C_mul_le _ _).trans
      ((dq i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))), fun t ht => ?_⟩
  simp only [eval_eq_sum_range (p := p), eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
    (by unfold dot; fun_prop) _ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, eq i t ht]
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
