import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRadii

/-! # The scalar kernel along a spherical chord

The leading correction involves only the source offset, so every
estimate vanishes for a pole at the centre. The quadratic bound
includes the norm of the vector multiplying the scalar remainder.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionScalar

open Metric (sphere)
open RayPruneSectionPower RayPruneSectionRadii
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {c p x y : Space} {R : ℝ} {a b D A : ℝ}

theorem cube (ap : 0 < A) (lo : A/2 ≤ a) (hi : A/2 ≤ b) :
    |1/b^3 - 1/a^3| ≤ 48 * |b-a| / A^4 := by
  have h := reciprocal (half_pos ap) lo hi 2
  norm_num only at h
  refine h.trans_eq ?_
  rw [div_pow]
  ring

theorem fifth (ap : 0 < A) (lo : A/2 ≤ a) (hi : A/2 ≤ b) :
    |3/b^5 - 3/a^5| ≤ 960 * |b-a| / A^6 := by
  have h := reciprocal (half_pos ap) lo hi 4
  norm_num only at h
  rw [show 3/b^5-3/a^5 = 3*(1/b^5-1/a^5) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  rw [div_pow]
  ring

theorem change (rp : 0 < R) (split : Split c R p)
    (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) :
    |1/dist y p^3 - 1/dist x p^3| ≤ 96 * rate c R p * ‖y-x‖ := by
  have ap := positive rp c p
  apply (cube ap (radii rp split hx).1 (radii rp split hy).1).trans
  have low := variation rp split hx hy
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low
    (by norm_num : (0:ℝ) ≤ 48)) (pow_nonneg ap.le 4)).trans_eq
  unfold rate
  field_simp
  ring

theorem second (rp : 0 < R) (split : Split c R p)
    (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) :
    |1/dist y p^3 - 1/dist x p^3 - 3/dist x p^5*⟪p-c,y-x⟫| * dist x p ≤
      3072 * rate c R p * ‖y-x‖^2 := by
  have ap := positive rp c p
  obtain ⟨lo,hi⟩ := radii rp split hx
  have err := remainder (half_pos ap) lo (radii rp split hy).1 (chord hx hy p)
  have low := pow_le_pow_left₀ (abs_nonneg _) (variation rp split hx hy) 2
  refine (mul_le_mul err hi dist_nonneg (by positivity)).trans ?_
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 12))
      (pow_nonneg (half_pos ap).le 5))
      (by positivity : 0 ≤ 2*RayPruneSectionRadii.scale c R p)).trans
  have below : dist c p ≤ RayPruneSectionRadii.scale c R p := le_max_right ..
  unfold rate
  field_simp
  linarith only [mul_le_mul_of_nonneg_right below
    (show 0 ≤ dist c p * ‖y-x‖^2 by positivity)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionScalar
