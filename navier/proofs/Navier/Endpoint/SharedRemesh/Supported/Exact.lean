import Navier.Endpoint.SharedRemesh.Supported.Basic

/-! Direct integer replay of supported transfer and strict dual certificates. -/

namespace Navier.Endpoint.SharedRemesh.Supported

open JointProbeBudget Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- Ordered exact amounts and the admitted relation on the same cell indices. -/
structure WordProblem (n m : ℕ) where
  allowed : Fin (n + 1) → Fin (m + 1) → Bool
  sourceActual : Fin (n + 1) → ℕ
  sourceReference : Fin (n + 1) → ℕ
  targetActual : Fin (m + 1) → ℕ
  targetReference : Fin (m + 1) → ℕ

def WordProblem.toProblem {n m : ℕ} (P : WordProblem n m) : Problem n m where
  allowed j i := P.allowed j i = true
  sourceActual j := P.sourceActual j
  sourceReference j := P.sourceReference j
  targetActual i := P.targetActual i
  targetReference i := P.targetReference i
  sourceActual_nonneg _ := Nat.cast_nonneg _
  sourceReference_nonneg _ := Nat.cast_nonneg _
  targetActual_nonneg _ := Nat.cast_nonneg _
  targetReference_nonneg _ := Nat.cast_nonneg _

/-- The same denominator scales every column and both amount equations. -/
structure Primal (n m : ℕ) where
  denominator : ℕ
  numerator : Matrix (Fin (m + 1)) (Fin (n + 1)) ℕ

structure Dual (n m : ℕ) where
  actual : Fin (m + 1) → ℤ
  reference : Fin (m + 1) → ℤ
  sourceUpper : Fin (n + 1) → ℤ

namespace WordProblem

variable {n m : ℕ} (P : WordProblem n m)

/-- Dense specification for replay. A sparse encoding must refine these sums and zeros. -/
def checkPrimal (c : Primal n m) : Bool :=
  decide (0 < c.denominator ∧
    (∀ i j, P.allowed j i = false → c.numerator i j = 0) ∧
    (∀ j, ∑ i, c.numerator i j = c.denominator) ∧
    (∀ i, ∑ j, c.numerator i j * P.sourceActual j = c.denominator * P.targetActual i) ∧
    (∀ i, ∑ j, c.numerator i j * P.sourceReference j = c.denominator * P.targetReference i))

def checkDual (c : Dual n m) : Bool :=
  decide ((∀ i j, P.allowed j i = true →
      (P.sourceActual j : ℤ) * c.actual i + (P.sourceReference j : ℤ) * c.reference i ≤
        c.sourceUpper j) ∧
    (∑ j, c.sourceUpper j) <
      ∑ i, ((P.targetActual i : ℤ) * c.actual i + (P.targetReference i : ℤ) * c.reference i))

theorem checkPrimal_sound (c : Primal n m) (accepted : P.checkPrimal c = true) :
    ∃ T : Transfer n m, P.toProblem.Transfers T ∧
      ∀ i j, T.matrix i j = (c.numerator i j : ℝ) / c.denominator := by
  unfold checkPrimal at accepted
  obtain ⟨hd, support, columns, actual, reference⟩ := of_decide_eq_true accepted
  have hden : (c.denominator : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  let t : Flow n m := fun i j => (c.numerator i j : ℝ) / c.denominator
  have hcolumn (j : Fin (n + 1)) : ∑ i, t i j = 1 := by
    have hs : (∑ i, (c.numerator i j : ℝ)) = c.denominator := by exact_mod_cast columns j
    simp only [t, div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ hden]
  have transports (source : Fin (n + 1) → ℕ) (target : Fin (m + 1) → ℕ)
      (h : ∀ i, ∑ j, c.numerator i j * source j = c.denominator * target i) :
      t *ᵥ (fun j => (source j : ℝ)) = fun i => (target i : ℝ) := by
    funext i
    have hs : (∑ j, (c.numerator i j : ℝ) * (source j : ℝ)) =
        (c.denominator : ℝ) * (target i : ℝ) := by exact_mod_cast h i
    simp only [mulVec, dotProduct, t, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hs]
    rw [← div_eq_mul_inv]
    exact (div_eq_iff hden).mpr (mul_comm _ _)
  refine ⟨⟨t, fun i j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hcolumn⟩,
    ⟨?_, transports _ _ actual, transports _ _ reference⟩, fun _ _ => rfl⟩
  intro i j hn
  have hf : P.allowed j i = false := Bool.eq_false_iff.mpr hn
  simp [t, support i j hf]

theorem checkDual_sound (c : Dual n m) (accepted : P.checkDual c = true) :
    ¬ ∃ T : Transfer n m, P.toProblem.Transfers T := by
  unfold checkDual at accepted
  obtain ⟨upper, strict⟩ := of_decide_eq_true accepted
  refine P.toProblem.no_transfer_of_strict_dual
    (fun i => (c.actual i : ℝ)) (fun i => (c.reference i : ℝ))
    (fun j => (c.sourceUpper j : ℝ)) ?_ ?_
  · intro i j h
    have hu := upper i j h
    change (P.sourceActual j : ℝ) * (c.actual i : ℝ) +
      (P.sourceReference j : ℝ) * (c.reference i : ℝ) ≤ (c.sourceUpper j : ℝ)
    exact_mod_cast hu
  · change (∑ j, (c.sourceUpper j : ℝ)) <
      ∑ i, ((P.targetActual i : ℝ) * (c.actual i : ℝ) +
        (P.targetReference i : ℝ) * (c.reference i : ℝ))
    exact_mod_cast strict

end WordProblem

end Navier.Endpoint.SharedRemesh.Supported
