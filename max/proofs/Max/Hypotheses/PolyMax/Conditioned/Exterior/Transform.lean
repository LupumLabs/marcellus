import Max.Hypotheses.PolyMax.Conditioned.Exterior.Kernel
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! # From distant physical equilibria to an equation near the origin

The transformed equation is linear in the physical field at the original
point. Choosing the unit dipole direction makes its derivative at the
inversion center a scalar multiple of the identity, even for nonzero net
charge.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Exterior

open Electrostatics EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def transform (e y : Space) (a : ℝ) : Space →ₗ[ℝ] Space where
  toFun p := ⟪e,p⟫ • y - ⟪e,y⟫ • p + (a * ⟪p,y⟫) • e
  map_add' p q := by rw [inner_add_right, inner_add_left]; module
  map_smul' c p := by rw [real_inner_smul_right, real_inner_smul_left, RingHom.id_apply]; module

theorem inversion_norm (x : Space) : ‖inversion 0 1 x‖ = 1 / ‖x‖ := by
  rw [← dist_zero_right, dist_inversion_center, dist_zero_right, one_pow]

private theorem inversion_eq (x : Space) : inversion 0 1 x = (1 / ‖x‖)^2 • x := by
  simp [inversion]

private theorem distance_eq (x p : Space) (hx : 0 < ‖x‖) :
    Real.sqrt (denominator p (inversion 0 1 x)) = dist x p / ‖x‖ := by
  rw [denominator, inversion_norm, inversion_eq, real_inner_smul_right, real_inner_comm x p]
  rw [← Real.sqrt_sq (div_nonneg (dist_nonneg (x := x) (y := p)) hx.le)]
  congr 1
  rw [div_pow (dist x p), dist_eq_norm, norm_sub_sq_real]
  field_simp

private theorem kernel_eq (x p e : Space) (hx : 0 < ‖x‖) :
    kernel p e (inversion 0 1 x) =
      (‖x‖^3 / dist x p^3) • transform e (inversion 0 1 x) (-1/2) (p-x) := by
  rw [kernel, distance_eq x p hx, div_pow, inv_div]
  congr 1
  have hxy : ⟪x,inversion 0 1 x⟫ = 1 := by
    rw [inversion_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simp only [transform, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right, hxy]
  rw [inversion_eq, real_inner_smul_right]
  module

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem transformed_zero (e : Space) (hx : 0 < ‖x‖) (eq : field p q x = 0) :
    ∑ i, q i • kernel (p i) e (inversion 0 1 x) = 0 := by
  let T := transform e (inversion 0 1 x) (-1/2)
  calc
    _ = (-‖x‖^3) • T (field p q x) := by
      rw [field, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kernel_eq _ _ _ hx, map_smul, ← neg_sub, map_neg, weight]
      simp only [T, div_eq_mul_inv]
      module
    _ = _ := by rw [eq, map_zero, smul_zero]

theorem linear_sum (v : Space) (e : Space) (he : ‖e‖ = 1) {m : ℝ}
    (dipole : ∑ i, q i • p i = m • e) :
    ∑ i, q i • linear (p i) e v = m • v := by
  calc
    _ = transform e v 1 (∑ i, q i • p i) := by
      rw [map_sum]
      simp only [map_smul, transform, LinearMap.coe_mk, AddHom.coe_mk, one_mul, linear]
    _ = _ := by
      rw [dipole, map_smul]
      simp [transform, he]

end
end Max.Hypotheses.PolyMax.Conditioned.Exterior
