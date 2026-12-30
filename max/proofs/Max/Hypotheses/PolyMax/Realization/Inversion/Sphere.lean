import Max.Hypotheses.PolyMax.Realization.Inversion.Chart

/-! # The unit sphere in the two charts

On the sphere the charts have matching values and matching length factors.
Their common restriction is an involution. Thus either chart transforms
distances to a physical site using the same transformed site and weight.
-/

namespace Max.Hypotheses.PolyMax.Realization.Inversion

open EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {a : ℝ} {p x : Space}

theorem zero_ne_axis (ha : 0 < a) : (0 : Space) ≠ a • e := by
  intro h
  exact ha.ne (by rw [← norm_axis ha, ← h, norm_zero])

private theorem inner_ne (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) : p ≠ a • e := by
  intro h
  rw [h, norm_axis ha] at hp
  exact h1.ne hp

private theorem outer_ne (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) : p ≠ a⁻¹ • e := by
  intro h
  rw [h, norm_axis (inv_pos.mpr ha)] at hp
  exact ((one_lt_inv₀ ha).mpr h1).ne' hp

theorem hJ_pos (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) : 0 < hJ a p :=
  div_pos (div_pos (radius_pos ha h1) ha) (dist_pos.mpr (outer_ne ha h1 hp))

private theorem dist_axis (ha : 0 < a) (hp : ‖p‖ = 1) :
    dist p (a • e) = a * dist p (a⁻¹ • e) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ha.le dist_nonneg)).mp
  rw [mul_pow, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hp,
    norm_axis ha, norm_axis (inv_pos.mpr ha), real_inner_smul_right, real_inner_smul_right]
  field_simp
  ring

theorem hK_eq_hJ (ha : 0 < a) (hp : ‖p‖ = 1) : hK a p = hJ a p := by
  rw [hK, hJ, dist_axis ha hp, div_div]

theorem J_unit (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) : ‖J a p‖ = 1 := by
  have h : dist (J a p) 0 * dist p (a⁻¹ • e) = dist p (J a 0) * dist 0 (a⁻¹ • e) :=
    dist_inversion_mul_dist_center_eq (outer_ne ha h1 hp) (zero_ne_axis (inv_pos.mpr ha))
  rw [dist_zero_right, J_zero ha h1, dist_axis ha hp, dist_zero_left,
    norm_axis (inv_pos.mpr ha)] at h
  apply mul_right_cancel₀ (dist_ne_zero.mpr (outer_ne ha h1 hp))
  rw [h, one_mul]
  field_simp

private theorem flip_apply (x : Space) : flip x = x - (2 * ⟪e,x⟫) • e := by
  rw [flip, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  change -(2 • (⟪e,x⟫ / ‖e‖^2) • e - x) = _
  rw [neg_sub, norm_e, one_pow, div_one, mul_smul, two_smul, two_smul]

private theorem flip_sub (ha : 0 < a) (hp : ‖p‖ = 1) :
    flip (p - a • e) = p - a⁻¹ • e + (dist p (a • e) ^ 2 / a) • e := by
  have d : dist p (a • e) ^ 2 / a = a⁻¹ + a - 2 * ⟪e,p⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, norm_axis ha, real_inner_smul_right,
      real_inner_comm p]
    field_simp
    ring
  rw [flip_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_e, d]
  module

theorem K_eq_J (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) : K a p = J a p := by
  have c : hK a p ^ 2 * (dist p (a • e) ^ 2 / a) + a = a⁻¹ := by
    have hd := dist_ne_zero.mpr (inner_ne ha h1 hp)
    rw [hK, div_pow, radius_sq ha h1]
    field_simp
    ring
  rw [K_apply, J_apply, ← hK_eq_hJ ha hp, flip_sub ha hp, smul_add, smul_smul, add_assoc,
    ← add_smul, c]

private theorem hJ_J (ha : 0 < a) (h1 : a < 1) (hp : ‖p‖ = 1) :
    hJ a (J a p) = (hJ a p)⁻¹ := by
  have hr := radius_pos ha h1
  have hd := dist_ne_zero.mpr (outer_ne ha h1 hp)
  rw [hJ, J, dist_inversion_center, hJ]
  field_simp

theorem J_dist (ha : 0 < a) (h1 : a < 1) (hx : x ≠ a⁻¹ • e) (hp : ‖p‖ = 1) :
    dist (J a x) p = hJ a x / hJ a p * dist x (J a p) := by
  have h : dist (J a x) (J a (J a p)) = hJ a x * hJ a (J a p) * dist x (J a p) := by
    rw [hJ, hJ, div_mul_div_comm, ← sq]
    exact dist_inversion_inversion hx (outer_ne ha h1 (J_unit ha h1 hp)) _
  simpa only [J_involutive ha h1 p, hJ_J ha h1 hp, div_eq_mul_inv] using h

theorem K_dist (ha : 0 < a) (h1 : a < 1) (hx : x ≠ a • e) (hp : ‖p‖ = 1) :
    dist (K a x) p = hK a x / hJ a p * dist x (J a p) := by
  have hu := J_unit ha h1 hp
  have h : dist (K a x) (K a (J a p)) = hK a x * hK a (J a p) * dist x (J a p) := by
    rw [K, K, dist_add_right, flip.isometry.dist_eq, dist_sub_right, hK, hK,
      div_mul_div_comm, ← sq]
    exact dist_inversion_inversion hx (inner_ne ha h1 hu) _
  simpa only [K_eq_J ha h1 hu, J_involutive ha h1 p, hK_eq_hJ ha hu,
    hJ_J ha h1 hp, div_eq_mul_inv] using h

end
end Max.Hypotheses.PolyMax.Realization.Inversion
