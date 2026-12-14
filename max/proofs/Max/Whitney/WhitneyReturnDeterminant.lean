import Max.Remeshing.RemeshingSignedReturn
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Determinant comparison for positive loss and a single signed read -/

namespace Max.WhitneyReturnDeterminant

open Matrix
open RemeshingSignedReturn (witness_isLeast)

set_option autoImplicit false

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem det_one_sub_rankOne (u v : ι → K) :
    (1 - vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  rw [sub_eq_add_neg, ← Matrix.vecMulVec_neg, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, neg_dotProduct, ← sub_eq_add_neg]

/-- Factor the comparison determinant using the exact solve for the signed read. -/
theorem det_slack {D : Matrix ι ι K} {d y : ι → K} (solved : D *ᵥ y = d)
    {c : K} (hc : c ≠ 0) :
    (c • D - vecMulVec d d).det = D.det * c ^ Fintype.card ι * (1 - (d ⬝ᵥ y) / c) := by
  have col : D * vecMulVec (c⁻¹ • y) d = vecMulVec (c⁻¹ • d) d := by
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, solved]
  have factor : c • D - vecMulVec d d = D * (c • (1 - vecMulVec (c⁻¹ • y) d)) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, col, smul_sub]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [factor, Matrix.det_mul, Matrix.det_smul, det_one_sub_rankOne, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, div_eq_mul_inv, mul_comm (d ⬝ᵥ y) c⁻¹]

/-- With positive loss determinant, a single-read comparison is nonnegative
exactly when its determinant is nonnegative. A checked linear solve supplies
the read's representer in the loss form. -/
theorem determinant_iff [LinearOrder K] [IsStrictOrderedRing K]
    {D : Matrix ι ι K} (mass : D.toBilin'.IsPosSemidef)
    (hD : 0 < D.det) {d y : ι → K} (solved : D *ᵥ y = d) {c : K} (hc : 0 < c) :
    0 ≤ (c • D - vecMulVec d d).det ↔ ∀ x, (d ⬝ᵥ x) ^ 2 ≤ c * (x ⬝ᵥ (D *ᵥ x)) := by
  let read : (ι → K) →ₗ[K] K := dotProductBilin K K d
  have solve : D.toBilin' y = read := by
    apply LinearMap.ext
    intro x
    change D.toBilin' y x = d ⬝ᵥ x
    rw [mass.isSymm.eq]
    rw [Matrix.toBilin'_apply', solved, dotProduct_comm]
  have least := witness_isLeast mass solve
  have comparison : (∀ x, (d ⬝ᵥ x) ^ 2 ≤ c * (x ⬝ᵥ (D *ᵥ x))) ↔ d ⬝ᵥ y ≤ c := by
    constructor
    · intro h
      apply least.2
      refine ⟨hc.le, fun x => ?_⟩
      change (d ⬝ᵥ x) ^ 2 ≤ c * D.toBilin' x x
      simpa only [Matrix.toBilin'_apply'] using h x
    · intro h x
      have hx := (least.1.2 x).trans (mul_le_mul_of_nonneg_right h (mass.nonneg x))
      change (d ⬝ᵥ x) ^ 2 ≤ c * D.toBilin' x x at hx
      simpa only [Matrix.toBilin'_apply'] using hx
  rw [comparison, det_slack solved hc.ne', mul_nonneg_iff_of_pos_left (mul_pos hD (pow_pos hc _)),
    sub_nonneg, div_le_one hc]

/-- A singular loss can have a zero comparison determinant and a violating input. -/
theorem singular_loss_control :
    let D : Matrix (Fin 2) (Fin 2) ℚ := 0
    let d : Fin 2 → ℚ := ![1, 0]
    D.toBilin'.IsPosSemidef ∧
      (D - vecMulVec d d).det = 0 ∧
      ∃ x, x ⬝ᵥ (D *ᵥ x) < (d ⬝ᵥ x) ^ 2 := by
  dsimp only
  refine ⟨by simp, ?_, ![1, 0], ?_⟩
  · rw [zero_sub, Matrix.det_neg, Matrix.det_vecMulVec, mul_zero]
  · norm_num [dotProduct, Fin.sum_univ_two]

end Max.WhitneyReturnDeterminant
