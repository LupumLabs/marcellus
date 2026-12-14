import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-node moment correction

The nonconstant columns have mean zero and weighted Gram matrix I.
All bounds are squared so the same certificate works over the rationals.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

open Finset

structure MomentFrame (K ι κ : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [DecidableEq κ] where
  weight : ι → K
  value : ι → κ → K
  positive : ∀ i, 0 < weight i
  mass : ∑ i, weight i = 1
  centered : ∀ a, ∑ i, weight i * value i a = 0
  gram : ∀ a b, ∑ i, weight i * value i a * value i b = if a = b then 1 else 0

namespace MomentFrame

variable {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

variable (M : MomentFrame K ι κ) (h : κ → K)

def shift (i : ι) := ∑ a, M.value i a * h a

def charge (i : ι) := M.weight i * (1 + M.shift h i)

private theorem pair (f : ι → K) :
    ∑ i, f i * M.shift h i = ∑ a, (∑ i, f i * M.value i a) * h a := by
  simp only [shift, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem normalized : ∑ i, M.charge h i = 1 := by
  simp only [charge, mul_add, mul_one, sum_add_distrib, M.mass, M.pair, M.centered,
    zero_mul, sum_const_zero, add_zero]

theorem realizes (a : κ) : ∑ i, M.charge h i * M.value i a = h a := by
  have eq (i) : M.charge h i * M.value i a =
      M.weight i * M.value i a + M.weight i * M.value i a * M.shift h i := by
    rw [charge]
    ring
  simp only [eq, sum_add_distrib, M.centered, zero_add, M.pair, M.gram]
  simp

theorem energy : ∑ i, (M.charge h i - M.weight i) ^ 2 / M.weight i = ∑ a, h a ^ 2 := by
  have eq (i) : (M.charge h i - M.weight i) ^ 2 / M.weight i =
      (M.charge h i - M.weight i) * M.shift h i := by
    rw [charge, div_eq_iff (M.positive i).ne']
    ring
  simp_rw [eq]
  rw [M.pair]
  simp only [sub_mul, sum_sub_distrib, M.realizes, M.centered, sub_zero, sq]

/-- A separate row bound works even when the node norms vary. -/
theorem margin (i : ι)
    (small : 4 * (∑ a, M.value i a ^ 2) * (∑ a, h a ^ 2) ≤ 1) :
    M.weight i / 2 ≤ M.charge h i ∧ M.charge h i ≤ 3 * M.weight i / 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (M.value i) h
  have bound : 4 * M.shift h i ^ 2 ≤ 1 := by
    unfold shift
    linarith
  have lo : -(1/2) ≤ M.shift h i := by nlinarith [sq_nonneg (M.shift h i + 1/2)]
  have hi : M.shift h i ≤ 1/2 := by nlinarith [sq_nonneg (M.shift h i - 1/2)]
  unfold charge
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo (M.positive i).le]
  · linarith [mul_le_mul_of_nonneg_left hi (M.positive i).le]

/-- The orthogonal correction is also the unique minimum-energy one. -/
theorem pythagoras (q : ι → K) (hq : ∀ a, ∑ i, q i * M.value i a = h a) :
    ∑ i, (q i - M.weight i) ^ 2 / M.weight i =
      (∑ a, h a ^ 2) + ∑ i, (q i - M.charge h i) ^ 2 / M.weight i := by
  have orth : ∑ i, (q i - M.charge h i) * M.shift h i = 0 := by
    rw [M.pair]
    simp only [sub_mul, sum_sub_distrib, M.realizes, hq, sub_self, zero_mul, sum_const_zero]
  rw [← M.energy h, ← sum_add_distrib, ← add_zero (∑ i, (_ + _)), ← mul_zero (2 : K),
    ← orth, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold charge
  field_simp [(M.positive i).ne']
  ring

theorem optimal (q : ι → K) (hq : ∀ a, ∑ i, q i * M.value i a = h a) :
    (∑ i, (q i - M.weight i) ^ 2 / M.weight i) ≤ ∑ a, h a ^ 2 ↔ q = M.charge h := by
  have nonneg (i : ι) (_ : i ∈ univ) : 0 ≤ (q i - M.charge h i) ^ 2 / M.weight i :=
    div_nonneg (sq_nonneg _) (M.positive i).le
  constructor
  · rw [M.pythagoras h q hq, add_le_iff_nonpos_right]
    intro le
    have eq := (sum_eq_zero_iff_of_nonneg nonneg).mp (le.antisymm (sum_nonneg nonneg))
    funext i
    simpa [(M.positive i).ne', sub_eq_zero] using eq i (mem_univ i)
  · rintro rfl
    exact (M.energy h).le

/-- Four equally weighted nodes, with three orthogonal contrast columns. -/
def tetrahedron (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    MomentFrame K (Fin 4) (Fin 3) where
  weight _ := 1/4
  value := ![![-1,-1,-1], ![-1,1,1], ![1,-1,1], ![1,1,-1]]
  positive _ := by norm_num
  mass := by norm_num [Fin.sum_univ_succ]
  centered a := by fin_cases a <;> norm_num [Fin.sum_univ_succ]
  gram a b := by fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ]

/-- Each requested moment is just 1/2. Together they exceed the supporting
plane x+y+z ≤ 1, so even a different choice of nonnegative weights fails. -/
theorem half_unrealizable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (tetrahedron K).charge (fun _ => 1/2) 0 = -1/8 ∧
    ¬ ∃ q : Fin 4 → K, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ a, ∑ i, q i * (tetrahedron K).value i a = 1/2 := by
  constructor
  · norm_num [charge, shift, tetrahedron, Fin.sum_univ_succ]
  rintro ⟨q, hq, mass, moments⟩
  have hx := moments 0
  have hy := moments 1
  have hz := moments 2
  norm_num [tetrahedron, Fin.sum_univ_succ, Matrix.cons_val_two] at mass hx hy hz
  linarith [hq 0]

end MomentFrame

end
end Max.Hypotheses.Electrostatics
