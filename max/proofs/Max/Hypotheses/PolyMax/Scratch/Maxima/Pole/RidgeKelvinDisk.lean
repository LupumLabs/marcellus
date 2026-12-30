import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinMap
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

/-! # The marked line inverts to a circle through the pole

The pole c lies strictly above the wall through o with normal e. Under unit
inversion the wall becomes the sphere centred at c − e/(2⟪e,c−o⟫) through c.
The upper side maps to the exterior and the closed lower side maps into the
closed ball. In the common plane these are a circle and its two regions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinDisk

open EuclideanGeometry RidgeFar RidgeKelvinMap
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {c o e X v : Space} {b : ℝ}

/-- Centre of the inverted wall. -/
def center (c o e : Space) := c - (2 * ⟪e, c - o⟫)⁻¹ • e

/-- Radius of the inverted wall. -/
def radius (c o e : Space) := dist c (center c o e)

theorem radius_pos (h : 0 < ⟪e, c - o⟫) : 0 < radius c o e := by
  have ne : e ≠ 0 := fun he => by simp [he] at h
  rw [radius, center, dist_eq_norm, sub_sub_cancel, norm_smul]
  exact mul_pos (norm_pos_iff.mpr (by positivity)) (norm_pos_iff.mpr ne)

theorem center_plane (hc : ⟪v, c⟫ = b) (tangent : ⟪v, e⟫ = 0) :
    ⟪v, center c o e⟫ = b := by
  rw [center, inner_sub_right, real_inner_smul_right, tangent, mul_zero, sub_zero, hc]

/-- Squared radial excess after inversion, in terms of the original height. -/
theorem excess (h : 0 < ⟪e, c - o⟫) (hx : X ≠ c) :
    dist (inversion c 1 X) (center c o e) ^ 2 - radius c o e ^ 2 =
      ⟪e, X - o⟫ / (⟪e, c - o⟫ * dist X c ^ 2) := by
  have hd := dist_pos.mpr hx
  have inv := inversion_vsub_center c 1 X
  rw [vsub_eq_sub, vsub_eq_sub] at inv
  have pair : ⟪X - c, e⟫ = ⟪e, X - o⟫ - ⟪e, c - o⟫ := by
    rw [real_inner_comm, ← inner_sub_right, sub_sub_sub_cancel_right]
  rw [radius, center, dist_eq_norm, dist_eq_norm, sub_sub_cancel, sub_sub_eq_add_sub,
    add_sub_right_comm, norm_add_sq_real, add_sub_cancel_right, ← dist_eq_norm,
    dist_inversion_center, real_inner_smul_right, inv, real_inner_smul_left, pair]
  field_simp
  ring

/-- The strict upper side corresponds exactly to the exterior. -/
theorem outside (h : 0 < ⟪e, c - o⟫) (hx : X ≠ c) :
    radius c o e < dist (inversion c 1 X) (center c o e) ↔ 0 < ⟪e, X - o⟫ := by
  rw [← sq_lt_sq₀ (radius_pos h).le dist_nonneg, ← sub_pos, excess h hx]
  exact div_pos_iff_of_pos_right (mul_pos h (pow_pos (dist_pos.mpr hx) 2))

/-- Every point of the marked line maps to the circle. -/
theorem boundary (h : 0 < ⟪e, c - o⟫) (hx : ⟪e, X - o⟫ = 0) :
    dist (inversion c 1 X) (center c o e) = radius c o e := by
  have ne : X ≠ c := fun he => h.ne' (by rwa [← he])
  apply (sq_eq_sq₀ dist_nonneg (radius_pos h).le).mp
  rw [← sub_eq_zero, excess h ne, hx, zero_div]

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n} {C : ℝ}

/-- The transformed configuration has exactly three negative labels on the
circle. The remaining charges are positive on the closed disk. -/
theorem configuration (s : Single p q i l k v e b) (hc : 0 < C) :
    let O := center (p k) (p i) e
    let R := radius (p k) (p i) e
    0 < R ∧ ⟪v, O⟫ = b ∧ (∀ j, ⟪v, sites p k j⟫ = b) ∧
    (∀ j, j = i ∨ j = l ∨ j = k → load p q k C j < 0 ∧ dist (sites p k j) O = R) ∧
    ∀ j, j ≠ i → j ≠ l → j ≠ k → 0 < load p q k C j ∧ dist (sites p k j) O ≤ R := by
  have h : 0 < ⟪e, p k - p i⟫ := s.near
  refine ⟨radius_pos h, center_plane (s.level k) s.tangent,
    fun j => plane (s.level k) (s.level j), ?_, ?_⟩
  · rintro j (rfl | rfl | rfl)
    · rw [load, if_neg s.ki.symm]
      exact ⟨div_neg_of_neg_of_pos s.left (dist_pos.mpr (s.inj.ne s.ki.symm)),
        boundary h (by rw [sub_self, inner_zero_right])⟩
    · rw [load, if_neg s.kl.symm]
      exact ⟨div_neg_of_neg_of_pos s.right (dist_pos.mpr (s.inj.ne s.kl.symm)),
        boundary h s.perp⟩
    rw [load_pole, sites_pole]
    exact ⟨neg_neg_of_pos hc, rfl⟩
  intro j hi hl hk
  rw [load, if_neg hk]
  exact ⟨div_pos (s.pos j hi hl) (dist_pos.mpr (s.inj.ne hk)),
    le_of_not_gt fun gt => (s.far j hi hl hk).not_gt ((outside h (s.inj.ne hk)).mp gt)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinDisk
