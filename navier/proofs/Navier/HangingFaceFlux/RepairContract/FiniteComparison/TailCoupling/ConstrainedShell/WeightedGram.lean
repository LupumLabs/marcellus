import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.InertiaCertificate
import Mathlib.Tactic.FinCases

/-! A positive diagonal scaling turns a verified weighted row margin into
the bubble Gram coercivity used in the residual bound. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem form_const_diagonal (β : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ diagonal (fun _ : ι => β) *ᵥ x = β * (∑ i, (x i) ^ 2) := by
  rw [dotProduct, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mulVec_diagonal]; ring

/-- For a symmetric Gram with nonpositive off-diagonals, a positive weight vector with
`G w ≥ β w` certifies the same Euclidean coercivity for every vector. -/
theorem gram_floor_of_weighted_rows (G : Matrix ι ι ℝ) (hG : G.IsSymm)
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (β : ℝ) (hrow : ∀ i, β * w i ≤ (G *ᵥ w) i) (x : ι → ℝ) :
    β * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ G *ᵥ x := by
  let A := G - diagonal (fun _ : ι => β)
  let R := diagonal w * A * diagonal w
  have hentry (i j : ι) : R i j = w i * (G i j - if i = j then β else 0) * w j := by
    simp [R, A, diagonal_mul, mul_diagonal, diagonal_apply]
  have hsym : R.IsSymm := by
    ext i j
    rw [transpose_apply, hentry, hentry, hG.apply]
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [if_neg hij, if_neg (Ne.symm hij)]
      ring
  have hnonpos (i j : ι) (hij : i ≠ j) : R i j ≤ 0 := by
    rw [hentry, if_neg hij, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hw i).le (hoff i j hij)) (hw j).le
  have hsum (i : ι) : 0 ≤ ∑ j, R i j := by
    have hform : ∑ j, R i j = w i * ((G *ᵥ w) i - β * w i) := by
      calc
        _ = ∑ j, (w i * (G i j * w j) - if i = j then w i * (β * w i) else 0) := by
          refine sum_congr rfl fun j _ => ?_
          rw [hentry]
          by_cases hij : i = j
          · subst j
            simp only [if_true]
            ring
          · simp only [if_neg hij, sub_zero]
            ring
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, sum_ite_eq, if_pos (mem_univ i), mulVec, dotProduct, mul_sub]
    rw [hform]
    exact mul_nonneg (hw i).le (sub_nonneg.mpr (hrow i))
  have hdom : ModeCount.RowDominant R := by
    intro i
    have hsplit := sum_erase_add univ (R i) (mem_univ i)
    calc
      _ = -(∑ j ∈ univ.erase i, R i j) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun j hj => abs_of_nonpos (hnonpos i j (Ne.symm (ne_of_mem_erase hj)))
      _ ≤ R i i := by linarith only [hsplit, hsum i]
  let y (i : ι) := x i / w i
  have hy : diagonal w *ᵥ y = x := by
    ext i
    rw [mulVec_diagonal]
    change w i * (x i / w i) = x i
    rw [mul_comm, div_mul_cancel₀ _ (hw i).ne']
  have h := ModeCount.dominant_form_nonneg hsym hdom y
  have hcong : y ⬝ᵥ R *ᵥ y = x ⬝ᵥ A *ᵥ x := by
    rw [show R = (diagonal w)ᵀ * A * diagonal w by simp [R]]
    rw [mul_assoc, FiniteComparison.dotProduct_transpose_mul, ← mulVec_mulVec, hy]
  rw [hcong, show A *ᵥ x = G *ᵥ x - diagonal (fun _ : ι => β) *ᵥ x by
    simp [A, sub_mulVec], dotProduct_sub] at h
  rwa [form_const_diagonal, sub_nonneg] at h

/-- An entrywise enclosure charges at most the maximum radius row sum in Euclidean mass.
The diagonal deduction is in the same coordinates as the final positivity test. -/
theorem form_le_of_interval_rows (C A radius : Matrix ι ι ℝ) (hC : C.IsSymm) (hA : A.IsSymm)
    (herr : ∀ i j, |A i j - C i j| ≤ radius i j) (δ : ℝ)
    (hrow : ∀ i, ∑ j, radius i j ≤ δ) (x : ι → ℝ) :
    x ⬝ᵥ C *ᵥ x - δ * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ A *ᵥ x := by
  let R := A - C + diagonal (fun _ : ι => δ)
  have hsym : R.IsSymm := (hA.sub hC).add (isSymm_diagonal _)
  have hdom : ModeCount.RowDominant R := by
    intro i
    have hoff : ∑ j ∈ univ.erase i, |R i j| ≤ ∑ j ∈ univ.erase i, radius i j := by
      refine sum_le_sum fun j hj => ?_
      simpa [R, diagonal_apply, Ne.symm (ne_of_mem_erase hj)] using herr i j
    have hsum : (∑ j ∈ univ.erase i, radius i j) + radius i i ≤ δ := by
      rw [sum_erase_add univ (radius i) (mem_univ i)]
      exact hrow i
    have hi : -radius i i ≤ A i i - C i i := (abs_le.mp (herr i i)).1
    have hd : R i i = A i i - C i i + δ := by simp [R]
    linarith only [hoff, hsum, hi, hd]
  have h := ModeCount.dominant_form_nonneg hsym hdom x
  rw [show R *ᵥ x = A *ᵥ x - C *ᵥ x + diagonal (fun _ : ι => δ) *ᵥ x by
    simp [R, add_mulVec, sub_mulVec], dotProduct_add, dotProduct_sub, form_const_diagonal] at h
  linarith only [h]

private def weightControlGram : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 3]

/-- The first unweighted row has zero margin, although positive weights certify a half. -/
theorem weighted_rows_detect_half :
    (weightControlGram *ᵥ (fun _ => 1)) 0 = 0 ∧
      ∀ x : Fin 2 → ℝ, (1 / 2 : ℝ) * (∑ i, (x i) ^ 2) ≤
        x ⬝ᵥ weightControlGram *ᵥ x := by
  constructor
  · norm_num [weightControlGram, mulVec, dotProduct, Fin.sum_univ_two]
  · intro x
    apply gram_floor_of_weighted_rows weightControlGram _ _ ![2, 1] _ (1 / 2) _ x
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [weightControlGram]
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [weightControlGram, mulVec, dotProduct, Fin.sum_univ_two]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
