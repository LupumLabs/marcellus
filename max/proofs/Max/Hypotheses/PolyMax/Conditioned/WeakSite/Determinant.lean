import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-! # Determinant control from a single weak direction -/

namespace Max.Hypotheses.PolyMax.Conditioned.WeakSite

open Finset

set_option autoImplicit false
noncomputable section

private def basis := PiLp.basisFun 2 ℝ (Fin 3)

private theorem coord_det (A : Space →ₗ[ℝ] Space) :
    |LinearMap.det A| ≤ 6 * (‖A (basis 0)‖ * ‖A (basis 1)‖ * ‖A (basis 2)‖) := by
  rw [← LinearMap.det_toMatrix basis, Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have term (σ : Equiv.Perm (Fin 3)) :
      |Equiv.Perm.sign σ • ∏ j, LinearMap.toMatrix basis basis A (σ j) j| ≤
        ‖A (basis 0)‖ * ‖A (basis 1)‖ * ‖A (basis 2)‖ := by
    have bound (j) : |LinearMap.toMatrix basis basis A (σ j) j| ≤ ‖A (basis j)‖ := by
      rw [LinearMap.toMatrix_apply, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    have h := prod_le_prod (s := univ) (fun j _ => abs_nonneg _) (fun j _ => bound j)
    rw [← Finset.abs_prod] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
      simpa [e, Fin.prod_univ_three, mul_assoc] using h
  apply (sum_le_sum (fun σ _ => term σ)).trans_eq
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Put the weak direction in the first column by an orthogonal reflection. -/
theorem det_bound {A : Space →L[ℝ] Space} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (bound : ∀ v, ‖A v‖ ≤ b * ‖v‖) {u : Space} (hu : ‖u‖ = 1) (weak : ‖A u‖ ≤ c) :
    |A.det| ≤ 6 * (c * b * b) := by
  have norm (j) : ‖basis j‖ = 1 := by simp [basis]
  let K := (ℝ ∙ (basis 0 - u))ᗮ
  let B := A.toLinearMap.comp K.reflection.toLinearMap
  have d : |LinearMap.det B| = |A.det| := by
    rw [show B = _ from rfl, LinearMap.det_comp, abs_mul, Submodule.det_reflection,
      abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have one (j) : ‖B (basis j)‖ ≤ b := by
    change ‖A (K.reflection (basis j))‖ ≤ b
    simpa only [K.reflection.norm_map, norm, mul_one] using bound (K.reflection (basis j))
  have zero : ‖B (basis 0)‖ ≤ c := by
    change ‖A (K.reflection (basis 0))‖ ≤ _
    rw [show K.reflection (basis 0) = u from Submodule.reflection_sub ((norm 0).trans hu.symm)]
    exact weak
  rw [← d]
  exact (coord_det B).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul zero (one 1) (norm_nonneg _) hc) (one 2)
      (norm_nonneg _) (mul_nonneg hc hb)) (by norm_num))

end
end Max.Hypotheses.PolyMax.Conditioned.WeakSite
