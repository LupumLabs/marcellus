import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Moments one short of a square Vandermonde system

Testing against a monic product of linear factors gives the same answer
as testing against its leading monomial. Omitting one node gives a
formula that remains valid when nodes coincide.
-/

namespace Max.Hypotheses.PolyMax.Extremal

open Finset

set_option autoImplicit false

variable {ι K : Type*} [Fintype ι] [Field K] {c t : ι → K} {n : ℕ}

private theorem test_product (mom : ∀ k < n, ∑ i, c i * t i ^ k = 0)
    (s : Finset ι) (k : ℕ) (hk : k + s.card ≤ n) :
    ∑ i, c i * t i ^ k * ∏ j ∈ s, (t i - t j) = ∑ i, c i * t i ^ (k + s.card) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hk ⊢
    have step (i : ι) :
        c i * t i ^ k * ∏ j ∈ insert a s, (t i - t j) =
          c i * t i ^ (k + 1) * ∏ j ∈ s, (t i - t j) -
            (c i * t i ^ k * ∏ j ∈ s, (t i - t j)) * t a := by
      rw [prod_insert ha, pow_succ]
      ring
    simp_rw [step]
    rw [sum_sub_distrib, ← sum_mul, ih (k+1) (by omega), ih k (by omega),
      mom (k+s.card) (by omega), zero_mul, sub_zero, Nat.add_right_comm k 1, Nat.add_assoc]

variable [DecidableEq ι]

/-- Even with collisions, the weighted product of differences is independent
of the omitted node. -/
theorem weighted_product (card : Fintype.card ι = n + 1)
    (mom : ∀ k < n, ∑ i, c i * t i ^ k = 0) (a : ι) :
    c a * ∏ j ∈ univ.erase a, (t a - t j) = ∑ i, c i * t i ^ n := by
  have size : (univ.erase a).card = n := by simp [card]
  have h := test_product mom (univ.erase a) 0 (by simp [size])
  simp only [pow_zero, mul_one, zero_add, size] at h
  rw [← h, sum_eq_single_of_mem a (mem_univ _)]
  intro i _ hi
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ _⟩) (sub_self _))

theorem product_ne_zero_at (a : ι) (ha : ∀ i, i ≠ a → t i ≠ t a) :
    ∏ j ∈ univ.erase a, (t a - t j) ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ha j (mem_erase.mp hj).1).symm

theorem no_singleton (card : Fintype.card ι = n + 1)
    (mom : ∀ k < n, ∑ i, c i * t i ^ k = 0)
    {i j : ι} (hne : i ≠ j) (eq : t i = t j) (a : ι) (ha : c a ≠ 0) :
    ∃ l, l ≠ a ∧ t l = t a := by
  by_contra! h
  apply mul_ne_zero ha (product_ne_zero_at a h)
  rw [weighted_product card mom, ← weighted_product card mom i,
    prod_eq_zero (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) (sub_eq_zero.mpr eq), mul_zero]

/-- With positive moments zero, a test polynomial of degree at most n−1
integrates to its constant term times the total mass. -/
theorem value_product (card : Fintype.card ι = n)
    (mom : ∀ k < n - 1, ∑ i, c i * t i ^ (k + 1) = 0) (a : ι) :
    c a * ∏ j ∈ univ.erase a, (t a - t j) = (∑ i, c i) * ∏ j ∈ univ.erase a, -t j := by
  have hm : ∀ k < n - 1, ∑ i, c i * t i * t i ^ k = 0 := by
    intro k hk
    simpa only [mul_assoc, pow_succ'] using mom k hk
  have test (s : Finset ι) (hs : s.card ≤ n - 1) :
      ∑ i, c i * ∏ j ∈ s, (t i - t j) = (∑ i, c i) * ∏ j ∈ s, -t j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [card_insert_of_notMem hb] at hs
      have h := test_product hm s 0 (by omega)
      simp only [zero_add, pow_zero, mul_one] at h
      rw [hm _ hs] at h
      have step (i : ι) :
          c i * ∏ j ∈ insert b s, (t i - t j) =
            c i * t i * ∏ j ∈ s, (t i - t j) -
              (c i * ∏ j ∈ s, (t i - t j)) * t b := by
        rw [prod_insert hb]
        ring
      simp_rw [step]
      rw [sum_sub_distrib, ← sum_mul, h, ih (by omega), prod_insert hb]
      ring
  rw [← test (univ.erase a) (by simp [card]), sum_eq_single_of_mem a (mem_univ _)]
  intro i _ hi
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ _⟩) (sub_self _))

end Max.Hypotheses.PolyMax.Extremal
