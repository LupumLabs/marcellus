import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.RCLike.Basic

/-! # Joint budget for small roots of a single relation

Synthetic division by X − a with |a| ≤ 1/2 at most doubles the maximum
coefficient. Each distinct small root thus spends all but one bit of its
smallness from the same coefficient bound. The argument works over the
reals without a separate estimate for the other roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProduct

open Polynomial Finset

set_option autoImplicit false

variable {α : Type*} {s : Finset α} {v : α → ℝ} {p q : ℝ[X]} {a B : ℝ}

theorem quotient (fac : p = (X - C a) * q) (small : 2 * |a| ≤ 1)
    (bound : ∀ i, |p.coeff i| ≤ B) (i : ℕ) : |q.coeff i| ≤ 2 * B := by
  have hB := (abs_nonneg _).trans (bound 0)
  by_cases nz : q.coeff i = 0
  · rw [nz, abs_zero]
    positivity
  obtain ⟨j, _, top⟩ := q.support.exists_max_image (fun k => |q.coeff k|)
    ⟨i, mem_support_iff.mpr nz⟩
  refine (top i (mem_support_iff.mpr nz)).trans ?_
  have next : |q.coeff (j + 1)| ≤ |q.coeff j| := by
    by_cases hz : q.coeff (j + 1) = 0
    · rw [hz, abs_zero]
      exact abs_nonneg _
    exact top _ (mem_support_iff.mpr hz)
  have step := bound (j + 1)
  rw [fac, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at step
  have lower := (abs_sub_abs_le_abs_sub _ _).trans step
  rw [abs_mul] at lower
  linarith only [lower, next, mul_le_mul_of_nonneg_right small (abs_nonneg (q.coeff (j + 1)))]

theorem product (inj : Set.InjOn v (s : Set α)) (small : ∀ i ∈ s, 2 * |v i| ≤ 1)
    (roots : ∀ i ∈ s, p.eval (v i) = 0) (bound : ∀ i, |p.coeff i| ≤ B) :
    |p.coeff 0| ≤ B * ∏ i ∈ s, 2 * |v i| := by
  classical
  induction s using Finset.induction_on generalizing p B with
  | empty => simpa using bound 0
  | @insert i t hi ih =>
    have here := mem_insert_self i t
    have sub : t ⊆ insert i t := subset_insert i t
    obtain ⟨q, fac⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot (v i) from roots i here)
    have zero (j) (hj : j ∈ t) : q.eval (v j) = 0 := by
      have eq := roots j (sub hj)
      rw [fac, eval_mul, eval_sub, eval_X, eval_C] at eq
      exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr fun e =>
        hi (inj (sub hj) here e ▸ hj))
    have prev := ih (inj.mono sub) (fun j hj => small j (sub hj)) zero
      (quotient fac (small i here) bound)
    rw [fac, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, abs_neg, abs_mul,
      prod_insert hi]
    exact (mul_le_mul_of_nonneg_left prev (abs_nonneg (v i))).trans_eq (by ring)

theorem bits {cost : α → ℕ} {b : ℕ} (inj : Set.InjOn v (s : Set α))
    (small : ∀ i ∈ s, (2 : ℝ) ^ (cost i + 1) * |v i| ≤ 1)
    (roots : ∀ i ∈ s, p.eval (v i) = 0) (anchor : 1 ≤ |p.coeff 0|)
    (bound : ∀ i, |p.coeff i| ≤ (2 : ℝ) ^ b) : ∑ i ∈ s, cost i ≤ b := by
  have term (i) (hi : i ∈ s) : (2 : ℝ) ^ cost i * (2 * |v i|) ≤ 1 := by
    rw [← mul_assoc, ← pow_succ]
    exact small i hi
  have near (i) (hi : i ∈ s) : 2 * |v i| ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans (term i hi)
  have h := anchor.trans (product inj near roots bound)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  refine (le_mul_of_one_le_right (by positivity) h).trans ?_
  rw [mul_left_comm, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact mul_le_of_le_one_right (by positivity) (prod_le_one (fun _ _ => by positivity) term)

end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProduct
