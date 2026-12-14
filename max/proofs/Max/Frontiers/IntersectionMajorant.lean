import Max.Frontiers.MixedPairing
import Mathlib.Tactic.FieldSimp

/-! A weighted Schur bound for a finite table of physical parent intersections. -/

namespace Max.IntersectionMajorant

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

variable {P Q K : Type*} [Fintype P] [Fintype Q]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mixed_eq_sum (a : Matrix P Q K) (u : P → K) (v : Q → K) :
    mixed a u v = ∑ pair : P × Q, a pair.1 pair.2 * u pair.1 * v pair.2 := by
  simp only [mixed, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The two weighted marginal bounds charge every entry. The squared estimate
works over ordered fields and needs no computation of square roots. -/
theorem weighted_schur_squared (a : Matrix P Q K) (p : P → K) (q : Q → K) (r c : K)
    (nonnegative : ∀ k l, 0 ≤ a k l) (positiveP : ∀ k, 0 < p k) (positiveQ : ∀ l, 0 < q l)
    (rows : ∀ k, (∑ l, a k l * q l) ≤ r * p k)
    (columns : ∀ l, (∑ k, a k l * p k) ≤ c * q l)
    (u : P → K) (v : Q → K) :
    (mixed a u v)^2 ≤ (r * c) * (∑ k, (u k)^2) * (∑ l, (v l)^2) := by
  let rowCharge : P × Q → K := fun kl => a kl.1 kl.2 * q kl.2 * ((u kl.1)^2 / p kl.1)
  let columnCharge : P × Q → K := fun kl => a kl.1 kl.2 * p kl.1 * ((v kl.2)^2 / q kl.2)
  have rowNonnegative (kl : P × Q) : 0 ≤ rowCharge kl :=
    mul_nonneg (mul_nonneg (nonnegative _ _) (positiveQ _).le)
      (div_nonneg (sq_nonneg _) (positiveP _).le)
  have columnNonnegative (kl : P × Q) : 0 ≤ columnCharge kl :=
    mul_nonneg (mul_nonneg (nonnegative _ _) (positiveP _).le)
      (div_nonneg (sq_nonneg _) (positiveQ _).le)
  have rowBound : (∑ kl, rowCharge kl) ≤ r * ∑ k, (u k)^2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      (∑ l, rowCharge (k, l)) = (∑ l, a k l * q l) * ((u k)^2 / p k) := by
        simp only [Finset.sum_mul, rowCharge]
      _ ≤ (r * p k) * ((u k)^2 / p k) :=
        mul_le_mul_of_nonneg_right (rows k) (div_nonneg (sq_nonneg _) (positiveP k).le)
      _ = r * (u k)^2 := by field_simp [(positiveP k).ne']
  have columnBound : (∑ kl, columnCharge kl) ≤ c * ∑ l, (v l)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    calc
      (∑ k, columnCharge (k, l)) = (∑ k, a k l * p k) * ((v l)^2 / q l) := by
        simp only [Finset.sum_mul, columnCharge]
      _ ≤ (c * q l) * ((v l)^2 / q l) :=
        mul_le_mul_of_nonneg_right (columns l) (div_nonneg (sq_nonneg _) (positiveQ l).le)
      _ = c * (v l)^2 := by field_simp [(positiveQ l).ne']
  calc
    (mixed a u v)^2 ≤ (∑ kl, rowCharge kl) * ∑ kl, columnCharge kl := by
      rw [mixed_eq_sum]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun kl _ => rowNonnegative kl) (fun kl _ => columnNonnegative kl) (fun kl _ => le_of_eq ?_)
      dsimp [rowCharge, columnCharge]
      have hp := (positiveP kl.1).ne'
      have hq := (positiveQ kl.2).ne'
      field_simp
    _ ≤ (r * ∑ k, (u k)^2) * (c * ∑ l, (v l)^2) :=
      mul_le_mul rowBound columnBound (Finset.sum_nonneg fun kl _ => columnNonnegative kl)
        ((Finset.sum_nonneg fun kl _ => rowNonnegative kl).trans rowBound)
    _ = (r * c) * (∑ k, (u k)^2) * (∑ l, (v l)^2) := by ring

variable {I X : Type*} [Fintype I] [Fintype X]

/-- Compose a parent-pair majorant with the signed intersection action and the
physical energy budgets. The action identity includes every contribution,
and local domination must hold on the actual registered reconstructions. -/
theorem uniform_squared (actual : Matrix I X K) (currentGram : Matrix I I K)
    (fieldGram : Matrix X X K) (a : Matrix P Q K) (boundSq : K)
    (piece : P → Q → (I → K) → (X → K) → K)
    (currentNorm : (I → K) → P → K) (fieldNorm : (X → K) → Q → K)
    (boundNonnegative : 0 ≤ boundSq)
    (majorantBound : ∀ u v, (mixed a u v)^2 ≤
      boundSq * (∑ k, (u k)^2) * (∑ l, (v l)^2))
    (action : ∀ i e, mixed actual i e = ∑ k, ∑ l, piece k l i e)
    (localBound : ∀ k l i e, |piece k l i e| ≤ a k l * currentNorm i k * fieldNorm e l)
    (currentBudget : ∀ i, (∑ k, (currentNorm i k)^2) ≤ energy currentGram i)
    (fieldBudget : ∀ e, (∑ l, (fieldNorm e l)^2) ≤ energy fieldGram e) :
    UniformBound actual currentGram fieldGram boundSq := by
  intro i e
  have dominated : |mixed actual i e| ≤ mixed a (currentNorm i) (fieldNorm e) := by
    have signedSum : mixed actual i e = ∑ kl : P × Q, piece kl.1 kl.2 i e := by
      rw [Fintype.sum_prod_type, action]
    rw [signedSum, mixed_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kl _ => ?_)
    exact localBound kl.1 kl.2 i e
  have currentNonnegative : 0 ≤ energy currentGram i :=
    (Finset.sum_nonneg fun k _ => sq_nonneg (currentNorm i k)).trans (currentBudget i)
  calc
    (mixed actual i e)^2 ≤ (mixed a (currentNorm i) (fieldNorm e))^2 :=
      sq_le_sq.mpr (dominated.trans (le_abs_self _))
    _ ≤ boundSq * (∑ k, (currentNorm i k)^2) * (∑ l, (fieldNorm e l)^2) :=
      majorantBound (currentNorm i) (fieldNorm e)
    _ ≤ boundSq * energy currentGram i * energy fieldGram e :=
      mul_le_mul (mul_le_mul_of_nonneg_left (currentBudget i) boundNonnegative) (fieldBudget e)
        (Finset.sum_nonneg fun l _ => sq_nonneg (fieldNorm e l))
        (mul_nonneg boundNonnegative currentNonnegative)

end Max.IntersectionMajorant

/-- info: 'Max.IntersectionMajorant.weighted_schur_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorant.weighted_schur_squared

/-- info: 'Max.IntersectionMajorant.uniform_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorant.uniform_squared
