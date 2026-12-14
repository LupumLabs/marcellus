import Max.Remeshing.RemeshingProjectionLedger
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Weighted forms for static pair certificates

A positive weight `a` splits the product in `PairCertificate` by the inequality
of arithmetic and geometric means. In coordinates on the fields fixed by the
source and orthogonal to the common space, the split form is the matrix
`2 * c * D - a * h hᵀ - G / a`.
-/

namespace Max.RemeshingProjectionLedgerForm

open Matrix RemeshingProjectionCycle RemeshingProjectionLedger
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `0 < a` and every field `y` fixed by `source` and orthogonal to the common space has
`a * ⟪e, y - target y⟫_ℝ ^ 2 + ‖y‖ ^ 2 / a ≤ 2 * c * ‖y - target y‖ ^ 2`, the pair has the static
certificate with coefficient `c`. -/
theorem pairCertificate_of_form {source target common : Projection H} {e : H} {a c : ℝ}
    (positive : 0 < a)
    (form : ∀ y, source y = y → common y = 0 →
      a * ⟪e, y - target y⟫_ℝ ^ 2 + ‖y‖ ^ 2 / a ≤ 2 * c * ‖y - target y‖ ^ 2) :
    PairCertificate source target common e c := by
  intro y hy hc
  have bound := form y hy hc
  set r := ⟪e, y - target y⟫_ℝ
  have split : (a * |r| - ‖y‖) ^ 2 / a = a * r ^ 2 + ‖y‖ ^ 2 / a - 2 * (|r| * ‖y‖) := by
    field_simp
    rw [← sq_abs r]
    ring
  have square := div_nonneg (sq_nonneg (a * |r| - ‖y‖)) positive.le
  linarith

/-- A pair certificate with coefficient `c` holds with every larger coefficient. -/
theorem pairCertificate_mono {source target common : Projection H} {e : H} {c d : ℝ}
    (pair : PairCertificate source target common e c) (le : c ≤ d) :
    PairCertificate source target common e d := fun y hy hc =>
  (pair y hy hc).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))

/-- If `target` fixes the read `e` and `0 ≤ c`, the pair has the static certificate with
coefficient `c`. -/
theorem pairCertificate_of_fixed_read {source target common : Projection H} {e : H} {c : ℝ}
    (fixed : target e = e) (nonneg : 0 ≤ c) : PairCertificate source target common e c := by
  intro y _ _
  have zero : ⟪e, y - target y⟫_ℝ = 0 := by
    rw [← fixed, target.symmetric, target.toLinearMap.map_sub, target.idempotent, sub_self,
      inner_zero_right]
  rw [zero, abs_zero, zero_mul]
  exact mul_nonneg nonneg (sq_nonneg _)

/-- If `M i j` is the inner product of `x i` and `y j`, the inner product of the combinations with
coefficients `u` and `w` is `u ⬝ᵥ (M *ᵥ w)`. -/
theorem inner_combination {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → H) (y : κ → H)
    (M : Matrix ι κ ℝ) (gram : ∀ i j, ⟪x i, y j⟫_ℝ = M i j) (u : ι → ℝ) (w : κ → ℝ) :
    ⟪∑ i, u i • x i, ∑ j, w j • y j⟫_ℝ = u ⬝ᵥ (M *ᵥ w) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gram, dotProduct,
    mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Let every field fixed by `source` and orthogonal to the common space be a combination of `ψ`.
Let `G` be the Gram matrix of `ψ`, `D` the Gram matrix of the `target` residuals of `ψ`, and `h`
the reads by `e` of those residuals. If `0 < a` and `2 * c * D - a * h hᵀ - G / a` is positive
semidefinite, the pair has the static certificate with coefficient `c`. -/
theorem pairCertificate_of_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    {source target common : Projection H} {e : H} {a c : ℝ}
    (ψ : ι → H) (G D : Matrix ι ι ℝ) (h : ι → ℝ) (positive : 0 < a)
    (spans : ∀ y, source y = y → common y = 0 → ∃ u : ι → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = G i j)
    (residual : ∀ i j, ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ = D i j)
    (read : ∀ i, ⟪e, ψ i - target (ψ i)⟫_ℝ = h i)
    (psd : ((2 * c) • D - a • vecMulVec h h - a⁻¹ • G).PosSemidef) :
    PairCertificate source target common e c := by
  apply pairCertificate_of_form positive
  intro y hy hc
  obtain ⟨u, rfl⟩ := spans y hy hc
  have shift : ∑ i, u i • ψ i - target (∑ i, u i • ψ i) =
      ∑ i, u i • (ψ i - target (ψ i)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  have norm_field : ‖∑ i, u i • ψ i‖ ^ 2 = u ⬝ᵥ (G *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, inner_combination ψ ψ G gram]
  have norm_residual : ‖∑ i, u i • ψ i - target (∑ i, u i • ψ i)‖ ^ 2 = u ⬝ᵥ (D *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, shift, inner_combination _ _ D residual]
  have read_residual : ⟪e, ∑ i, u i • ψ i - target (∑ i, u i • ψ i)⟫_ℝ = h ⬝ᵥ u := by
    rw [shift, inner_sum]
    simp only [real_inner_smul_right, read, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have nonneg := psd.dotProduct_mulVec_nonneg u
  simp only [star_trivial, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, op_smul_eq_mul] at nonneg
  rw [norm_field, norm_residual, read_residual, div_eq_inv_mul]
  rw [dotProduct_comm u h] at nonneg
  linarith [sq (h ⬝ᵥ u)]

end Max.RemeshingProjectionLedgerForm

/-- info: 'Max.RemeshingProjectionLedgerForm.pairCertificate_of_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedgerForm.pairCertificate_of_form

/-- info: 'Max.RemeshingProjectionLedgerForm.pairCertificate_of_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedgerForm.pairCertificate_of_coordinates
