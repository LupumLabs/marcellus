import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Hadamard's inequality over `ℂ`, row form.

The rows of `A` are vectors of `EuclideanSpace ℂ (Fin n)`. Against the Gram-Schmidt
orthonormal basis `g` of the rows, the row matrix is triangular, so its determinant is
`∏ ⟪g i, row i⟫`; the change from the standard basis to `g` has determinant of norm `1`; and
Cauchy-Schwarz bounds each factor by the row norm. No linear independence is assumed. -/

namespace Navier.Semantics.UnitSign.Separation

open Matrix Module InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- Hadamard's inequality: `‖det A‖ ≤ ∏ i, ‖row i‖₂`. -/
theorem norm_det_le_prod_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ i, √(∑ j, ‖A i j‖ ^ 2) := by
  classical
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (A i)
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have hcard : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let g := gramSchmidtOrthonormalBasis hcard v
  have hdet : e.toBasis.det v = A.det := by
    rw [Basis.det_apply]
    have : e.toBasis.toMatrix v = Aᵀ := by
      ext i j
      simp [Basis.toMatrix_apply, v, e]
    rw [this, det_transpose]
  have hsplit : e.toBasis.det v = e.toBasis.det g * g.toBasis.det v := by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det g.toBasis e.toBasis.det]
    simp
  have hunit : ‖e.toBasis.det g‖ = 1 := OrthonormalBasis.det_to_matrix_orthonormalBasis e g
  rw [← hdet, hsplit, norm_mul, hunit, one_mul, gramSchmidtOrthonormalBasis_det, norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  calc ‖inner ℂ (g i) (v i)‖ ≤ ‖g i‖ * ‖v i‖ := norm_inner_le_norm _ _
    _ = √(∑ j, ‖A i j‖ ^ 2) := by
      rw [g.orthonormal.1 i, one_mul, EuclideanSpace.norm_eq]

end

end Navier.Semantics.UnitSign.Separation

/-- info: 'Navier.Semantics.UnitSign.Separation.norm_det_le_prod_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.norm_det_le_prod_row
