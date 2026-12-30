import Max.Hypotheses.PolyMax.Bidegree.Pair
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A degree budget for separated determinants -/

namespace Max.Hypotheses.PolyMax.Bidegree

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each determinant term uses every column cost and every row budget exactly once. -/
theorem PairBound.det {A : Point α β → Point α β → Matrix ι ι ℝ} {c d : ι → Degree}
    (h : ∀ i j, PairBound (c j) (d i) (fun u v => A u v i j)) :
    PairBound (∑ i, c i) (∑ i, d i) (fun u v => (A u v).det) := by
  simp_rw [Matrix.det_apply']
  refine PairBound.sum_apply (P := fun σ u v =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, A u v (σ j) j) fun σ _ => ?_
  have prod := PairBound.prod_apply (cost := c) (total := fun j => d (σ j)) (s := Finset.univ)
    (P := fun j u v => A u v (σ j) j) fun j _ => h (σ j) j
  rw [Equiv.sum_comp σ d] at prod
  exact prod.smul ((Equiv.Perm.sign σ : ℤ) : ℝ)

end
end Max.Hypotheses.PolyMax.Bidegree
