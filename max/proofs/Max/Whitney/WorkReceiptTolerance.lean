import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local signed error certificate and its aggregate physical budget. -/

namespace Max.WorkReceiptTolerance

set_option autoImplicit false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On two fixed physical fields, positive semidefiniteness of the block
quadratic is equivalent to the squared error bound. Zero energies are allowed. -/
theorem block_bound_iff {a b e : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ x y : K, 0 ≤ a * x ^ 2 + 2 * e * x * y + b * y ^ 2) ↔ e ^ 2 ≤ a * b := by
  constructor
  · intro psd
    by_cases zero : a = 0
    · have he : e = 0 := by
        by_contra nonzero
        have h := psd (-(b + 1) / (2 * e)) 1
        have identity :
            a * (-(b + 1) / (2 * e)) ^ 2 +
              2 * e * (-(b + 1) / (2 * e)) * 1 + b * 1 ^ 2 = -1 := by
          rw [zero, zero_mul, zero_add]
          field_simp [nonzero]
          ring
        rw [identity] at h
        linarith
      simp [zero, he]
    · have positive : 0 < a := lt_of_le_of_ne ha (Ne.symm zero)
      have h := mul_nonneg positive.le (psd (-e / a) 1)
      have identity :
          a * (a * (-e / a) ^ 2 + 2 * e * (-e / a) * 1 + b * 1 ^ 2) = a * b - e ^ 2 := by
        field_simp [zero]
        ring
      rw [identity] at h
      exact sub_nonneg.mp h
  · intro bound x y
    by_cases zero : a = 0
    · have he : e = 0 := by
        have he2 : e ^ 2 ≤ (0 : K) ^ 2 := by simpa [zero] using bound
        exact abs_nonpos_iff.mp (by simpa using sq_le_sq.mp he2)
      simpa [zero, he] using mul_nonneg hb (sq_nonneg y)
    · have positive : 0 < a := lt_of_le_of_ne ha (Ne.symm zero)
      have h : 0 ≤ a * (a * x ^ 2 + 2 * e * x * y + b * y ^ 2) := by
        rw [show a * (a * x ^ 2 + 2 * e * x * y + b * y ^ 2) =
          (a * x + e * y) ^ 2 + (a * b - e ^ 2) * y ^ 2 by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr bound) (sq_nonneg _))
      by_contra! hn
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg positive hn)

/-- The budgets bound the summed physical restriction energies. A partition
uses the original energies. An overlapping cover needs verified majorants. -/
theorem sum_error_squared {P : Type*} [Fintype P] (err source test : P → K)
    (δ sourceBudget testBudget : K)
    (sourceNonneg : ∀ p, 0 ≤ source p) (testNonneg : ∀ p, 0 ≤ test p)
    (localBound : ∀ p, (err p) ^ 2 ≤ δ ^ 2 * source p * test p)
    (sourceBound : ∑ p, source p ≤ sourceBudget)
    (testBound : ∑ p, test p ≤ testBudget) :
    (∑ p, err p) ^ 2 ≤ δ ^ 2 * sourceBudget * testBudget := by
  have sourceBudgetNonneg : 0 ≤ sourceBudget :=
    (Finset.sum_nonneg fun p _ => sourceNonneg p).trans sourceBound
  calc
    (∑ p, err p) ^ 2 ≤ (∑ p, δ ^ 2 * source p) * ∑ p, test p :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun p _ => mul_nonneg (sq_nonneg δ) (sourceNonneg p))
        (fun p _ => testNonneg p) (fun p _ => localBound p)
    _ = δ ^ 2 * (∑ p, source p) * ∑ p, test p := by
      have pull : (∑ p, δ ^ 2 * source p) = δ ^ 2 * ∑ p, source p := by rw [Finset.mul_sum]
      rw [pull]
    _ ≤ δ ^ 2 * sourceBudget * testBudget :=
      mul_le_mul (mul_le_mul_of_nonneg_left sourceBound (sq_nonneg δ)) testBound
        (Finset.sum_nonneg fun p _ => testNonneg p) (mul_nonneg (sq_nonneg δ) sourceBudgetNonneg)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Repeated copies of the same error saturate the overlap charge. -/
theorem duplicated_piece_score (count : ℕ) (δ : K) :
    (∑ _ : Fin count, δ) ^ 2 = δ ^ 2 * count * count := by
  simp
  ring

end Max.WorkReceiptTolerance
