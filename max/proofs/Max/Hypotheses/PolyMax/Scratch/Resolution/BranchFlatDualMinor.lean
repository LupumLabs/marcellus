import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDual
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Quantitative simultaneous bounds on maximal minors

A real normalized vector testing the eighteen columns of the quadratic
multiplication matrix also tests every fifteen-column choice. Cramer's
identity and an elementary determinant estimate give the uniform
inequality 2^W |det| < 2^135 when the tensor entries are bounded by 12.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMinor

open Finset BranchFlatDualMatrix
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {T : Tensor} {W : ℕ} {u : Row → ℝ}

theorem entries (bd : ∀ a k l, |T a k l| ≤ 12) (r : Row) (c : Column) :
    |table T r c| ≤ 108 := by
  rw [table,Matrix.of_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Axis, ∑ _l : Axis, (12:ℝ) := by
      apply sum_le_sum
      intro k _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro l _
      split
      · exact bd _ _ _
      norm_num
    _ = _ := by norm_num

private theorem det_bound (M : Matrix Row Row ℝ) (bd : ∀ i j, |M i j| ≤ 108) :
    |M.det| < 108 * (2:ℝ)^135 := by
  rw [Matrix.det_apply']
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ : Equiv.Perm Row, (108:ℝ)^15 := by
      refine sum_le_sum fun s _ => ?_
      have unit : |((s.sign : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or s.sign with eq | eq <;> rw [eq] <;> norm_num
      rw [abs_mul,unit,one_mul,abs_prod]
      refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => bd (s i) i)).trans_eq ?_
      rw [prod_const,card_univ,rows]
    _ < _ := by
      rw [sum_const,card_univ,Fintype.card_perm,rows,nsmul_eq_mul]
      norm_num [Nat.factorial]

private theorem test (M : Matrix Row Row ℝ) (bd : ∀ i j, |M i j| ≤ 108)
    (small : ∀ i, (2:ℝ)^W * |(M *ᵥ u) i| < 1) (peak : ∃ r, |u r| = 1) :
    (2:ℝ)^W * |M.det| < (2:ℝ)^135 := by
  obtain ⟨r,norm⟩ := peak
  let c := 108 * (2:ℝ)^W
  have pos : 0 < c := by unfold c; positivity
  have bound (i j) : |M.updateCol r (c • (M *ᵥ u)) i j| ≤ 108 := by
    by_cases eq : j = r
    · rw [eq,Matrix.updateCol_self,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos pos,
        show c = _ from rfl,mul_assoc]
      linarith only [small i]
    rw [Matrix.updateCol_ne eq]
    exact bd i j
  have h := det_bound _ bound
  rw [Matrix.det_updateCol_smul,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos pos,abs_mul,norm,mul_one] at h
  unfold c at h
  linarith only [h]

/-- No ordering of the fifteen chosen columns is required. -/
def minor (T : Tensor) (σ : Row → Column) : ℝ :=
  ((table T).submatrix id σ).det

theorem minors (bd : ∀ a k l, |T a k l| ≤ 12) (weak : Nearly T W u) (σ : Row → Column) :
    (2:ℝ)^W * |minor T σ| < (2:ℝ)^135 := by
  rw [minor,← Matrix.det_transpose]
  exact test _ (fun i j => entries bd j (σ i)) (fun i => weak.small (σ i)) weak.attained

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMinor
