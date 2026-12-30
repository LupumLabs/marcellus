import Max.Hypotheses.PolyMax.Bidegree.Truncated.Cost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # A Pascal recursion with a terminal allowance

Choosing the spatial factor spends one slot. The two remaining branches
use respectively zero and one degrees of the second block. The terminal
allowance is only needed when all those degrees have been spent.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

set_option autoImplicit false

open Finset

private theorem partial_step (r h : ℕ) :
    partialSum (r+1) (h+1) = partialSum r (h+1) + partialSum r h := by
  unfold partialSum
  rw [sum_range_succ' _ (h+1), sum_range_succ' _ (h+1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
  omega

theorem binaryWith_mono (s r k : ℕ) {a b : ℕ} (le : a ≤ b) :
    binaryWith s r k a ≤ binaryWith s r k b := by
  unfold binaryWith
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ le)))) _

theorem binaryWith_terminal (s r k h : ℕ) : (r+s).choose k ≤ binaryWith s r k h := by
  have le := Nat.choose_le_choose k (show r ≤ r+s by omega)
  refine le_trans ?_ (binaryWith_mono s r k (Nat.zero_le h))
  simp [binaryWith, partialSum]
  exact (Nat.add_sub_of_le le).symm.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _
    (show 0 < 2^r by exact Nat.two_pow_pos _)) _)

theorem binaryWith_zero (s r h : ℕ) :
    binaryWith s r 0 (h+1) + binaryWith s r 0 h = binaryWith s (r+1) 0 (h+1) := by
  simp [binaryWith, partial_step]

private theorem main_step (r k h : ℕ) :
    (r+1).choose (k+1) * partialSum (r+1-(k+1)) (h+1) =
    r.choose k * partialSum (r-k) (h+1) +
    r.choose (k+1) * partialSum (r-(k+1)) (h+1) +
    r.choose (k+1) * partialSum (r-(k+1)) h := by
  rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, add_mul]
  by_cases lt : r < k+1
  · simp [Nat.choose_eq_zero_of_lt lt]
  conv_lhs => rhs; rw [show r-k = (r-(k+1))+1 by omega, partial_step]
  rw [mul_add, add_assoc]

theorem binaryWith_step (s r k h : ℕ) :
    binaryWith s r k (h+1) + binaryWith s r (k+1) (h+1) + binaryWith s r (k+1) h ≤
      binaryWith s (r+1) (k+1) (h+1) := by
  have le := Nat.choose_le_choose k (show r ≤ r+s by omega)
  have le' := Nat.choose_le_choose (k+1) (show r ≤ r+s by omega)
  have split : (r+1+s).choose (k+1) - (r+1).choose (k+1) =
      ((r+s).choose k - r.choose k) + ((r+s).choose (k+1) - r.choose (k+1)) := by
    rw [show r+1+s = r+s+1 by omega, Nat.choose_succ_succ' (r+s) k,
      Nat.choose_succ_succ' r k]
    omega
  unfold binaryWith
  rw [main_step, split, pow_succ, mul_two, add_mul, mul_add, mul_add]
  omega

theorem binary_mono (r k : ℕ) {a b : ℕ} (le : a ≤ b) : binary r k a ≤ binary r k b :=
  binaryWith_mono 7 r k le

theorem binary_terminal (r k h : ℕ) : (r+7).choose k ≤ binary r k h :=
  binaryWith_terminal 7 r k h

theorem binary_zero (r h : ℕ) :
    binary r 0 (h+1) + binary r 0 h = binary (r+1) 0 (h+1) :=
  binaryWith_zero 7 r h

theorem binary_step (r k h : ℕ) :
    binary r k (h+1) + binary r (k+1) (h+1) + binary r (k+1) h ≤
      binary (r+1) (k+1) (h+1) :=
  binaryWith_step 7 r k h

end Max.Hypotheses.PolyMax.Bidegree.Truncated
