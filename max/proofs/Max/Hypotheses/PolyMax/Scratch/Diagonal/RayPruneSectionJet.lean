import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionScalar

/-! # Spherical linearization of the physical field

The rank-one correction uses p−c instead of p−x. This is the
linearization of a restriction, with a quadratic chord remainder
even for nearly radial chords. It need not agree with the ambient
Jacobian on radial vectors.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionJet

open Metric (sphere)
open RayPruneSectionRadii RayPruneSectionScalar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {c p x y : Space} {R : ℝ}

def atom (p x : Space) := (1/dist x p^3) • (x-p)

def isotropic (R : ℝ) : Space →L[ℝ] Space :=
  (1/R^3) • ContinuousLinearMap.id ℝ Space

def jet (c p x : Space) : Space →L[ℝ] Space :=
  isotropic (dist x p) + (3/dist x p^5) • (innerSL ℝ (p-c)).smulRight (x-p)

theorem identity (c p x v : Space) :
    jet c p x v = (1/dist x p^3) • v + (3/dist x p^5*⟪p-c,v⟫) • (x-p) := by
  simp [jet,isotropic,smul_smul,inner_sub_left]

theorem split (c p x y : Space) :
    atom p y - atom p x - jet c p x (y-x) =
      (1/dist y p^3 - 1/dist x p^3) • (y-x) +
        (1/dist y p^3 - 1/dist x p^3 - 3/dist x p^5*⟪p-c,y-x⟫) • (x-p) := by
  rw [identity,atom,atom]
  module

theorem remainder (rp : 0 < R) (sep : Split c R p)
    (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) :
    ‖atom p y - atom p x - jet c p x (y-x)‖ ≤
      3168 * rate c R p * ‖y-x‖^2 := by
  rw [split]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← dist_eq_norm x p]
  linarith only [second rp sep hx hy,mul_le_mul_of_nonneg_right
    (change rp sep hx hy) (norm_nonneg (y-x))]

theorem linear (d v w : Space) (s : ℝ) :
    ‖(s*⟪d,v⟫) • w‖ ≤ |s| * ‖d‖ * ‖w‖ * ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm d v) (abs_nonneg s)) (norm_nonneg w)).trans_eq (by ring)

theorem inside (rp : 0 < R) (small : 2 * dist c p ≤ R) (on : x ∈ sphere c R)
    (v : Space) :
    ‖jet c p x v - isotropic R v‖ ≤ 96 * R * rate c R p * ‖v‖ := by
  have lo := (radii rp (.inl small) on).1
  rw [near small] at lo
  have xp := (half_pos rp).trans_le lo
  have below : |dist x p - R| ≤ dist c p := by
    rw [← Metric.mem_sphere.mp on,dist_comm x p,dist_comm x c,dist_comm c p]
    exact abs_dist_sub_le _ _ _
  have main := (cube rp (by linarith : R/2 ≤ R) lo).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left below
      (by norm_num : (0:ℝ) ≤ 48)) (pow_nonneg rp.le 4))
  have pert := linear (p-c) v (x-p) (3/dist x p^5)
  rw [abs_of_pos (by positivity : 0 < 3/dist x p^5),← dist_eq_norm p c,
    dist_comm p c,← dist_eq_norm x p] at pert
  have corr : 3/dist x p^5 * dist c p * dist x p ≤ 48 * dist c p/R^4 := by
    rw [show 3/dist x p^5 * dist c p * dist x p = 3 * dist c p / dist x p^4 by field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos rp) 4)
      (pow_le_pow_left₀ (half_pos rp).le lo _)).trans_eq (by rw [div_pow]; ring)
  rw [identity,isotropic,smul_apply,ContinuousLinearMap.id_apply,
    add_sub_right_comm,← sub_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,rate,near small]
  exact (add_le_add (mul_le_mul_of_nonneg_right main (norm_nonneg v))
    (pert.trans (mul_le_mul_of_nonneg_right corr (norm_nonneg v)))).trans_eq
      (by field_simp; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionJet
