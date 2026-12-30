import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Real.Basic

/-! # Lagrange denominators for quadratically spaced nodes -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false

open Finset

private theorem index_product {m i : ℕ} (hi : i ≤ m) :
    ∏ j ∈ (range (m+1)).erase i, Nat.dist i j = i.factorial * (m-i).factorial := by
  have split : (range (m+1)).erase i = range i ∪ Ico (i+1) (m+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have disj : Disjoint (range i) (Ico (i+1) (m+1)) := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact (mem_range.mp hj).not_ge (Nat.le_of_succ_le (mem_Ico.mp hj').1)
  rw [split, prod_union disj, prod_Ico_eq_prod_range, Nat.add_sub_add_right]
  congr 1
  · rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    exact prod_congr rfl fun j hj => Nat.dist_eq_sub_of_le_right (mem_range.mp hj).le
  · rw [Nat.factorial_eq_prod_range_add_one]
    refine prod_congr rfl fun j _ => ?_
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega

/-- The product of spacings at the node of rank `i` retains its exact binomial factor. -/
theorem spaced_product {m : ℕ} {x : ℕ → ℝ} {A : ℝ} (pos : 0 ≤ A)
    (sep : ∀ i j, i < j → j ≤ m → ((j-i:ℕ):ℝ)^2 ≤ A * (x j - x i))
    (i : ℕ) (hi : i ≤ m) :
    (m.factorial : ℝ)^2 ≤ (m.choose i : ℝ)^2 * A^m *
      ∏ j ∈ (range (m+1)).erase i, |x i - x j| := by
  have h : (∏ j ∈ (range (m+1)).erase i, (Nat.dist i j : ℝ)^2) ≤
      ∏ j ∈ (range (m+1)).erase i, A * |x i - x j| := by
    refine prod_le_prod (fun _ _ => sq_nonneg _) fun j hj => ?_
    obtain ⟨ne, hj⟩ := mem_erase.mp hj
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [Nat.dist_eq_sub_of_le_right lt.le]
      exact (sep j i lt hi).trans (mul_le_mul_of_nonneg_left (le_abs_self _) pos)
    · rw [Nat.dist_eq_sub_of_le gt.le, abs_sub_comm]
      exact (sep i j gt (Nat.le_of_lt_succ (mem_range.mp hj))).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) pos)
  rw [prod_pow, ← Nat.cast_prod, index_product hi, prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range] at h
  rw [← Nat.choose_mul_factorial_mul_factorial hi, mul_assoc (m.choose i), Nat.cast_mul,
    mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
