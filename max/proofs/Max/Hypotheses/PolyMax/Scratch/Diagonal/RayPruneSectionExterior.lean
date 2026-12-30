import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionJet

/-! # Keep the entire exterior linear field

At the centre the spherical correction for an exterior source is
its true ambient differential. Keeping this term in the model leaves
a price proportional to R divided by the fourth power of the
source distance. Neither the exterior value nor cancellation
between the exterior matrices is charged here.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExterior

open Metric (sphere)
open RayPruneSectionRadii RayPruneSectionScalar RayPruneSectionJet
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {c p x : Space} {R : ℝ}

theorem physical (c p v : Space) :
    jet c p c v = Conditioned.WeakSite.derivative 1 (c-p) v := by
  rw [identity,Conditioned.WeakSite.derivative_apply,dist_eq_norm]
  rw [show p-c = -(c-p) by abel,inner_neg_left]
  module

theorem estimate (dp : 0 < dist c p) (v : Space) :
    ‖jet c p c v‖ ≤ 4 / dist c p ^ 3 * ‖v‖ := by
  have high := linear (p-c) v (c-p) (3 / dist c p ^ 5)
  rw [abs_of_pos (by positivity : 0 < 3 / dist c p ^ 5),← dist_eq_norm p c,dist_comm p c,
    ← dist_eq_norm c p] at high
  rw [identity]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 / dist c p ^ 3)]
  exact (add_le_add le_rfl high).trans_eq (by field_simp; ring)

theorem expansion (c p x v : Space) :
    jet c p x v - jet c p c v =
      (1/dist x p^3 - 1/dist c p^3) • v +
        ((3/dist x p^5 - 3/dist c p^5)*⟪p-c,v⟫) • (c-p) +
        (3/dist x p^5*⟪p-c,v⟫) • (x-c) := by
  rw [identity,identity]
  module

theorem outside (rp : 0 < R) (wide : 2*R ≤ dist c p) (on : x ∈ sphere c R)
    (v : Space) : ‖jet c p x v - jet c p c v‖ ≤ 1104 * R * rate c R p * ‖v‖ := by
  have dp : 0 < dist c p := by linarith only [rp,wide]
  have lo := (radii rp (.inr wide) on).1
  rw [far rp wide] at lo
  have xp := (half_pos dp).trans_le lo
  have dx : |dist x p - dist c p| ≤ R :=
    (abs_dist_sub_le x c p).trans_eq (Metric.mem_sphere.mp on)
  have half : dist c p/2 ≤ dist c p := by linarith
  have main := (cube dp half lo).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left dx (by norm_num : (0:ℝ) ≤ 48)) (pow_nonneg dp.le _))
  have drift := (fifth dp half lo).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left dx (by norm_num : (0:ℝ) ≤ 960)) (pow_nonneg dp.le _))
  have extra : |3/dist x p^5| ≤ 96 / dist c p ^ 5 := by
    rw [abs_of_pos (by positivity : 0 < 3/dist x p^5)]
    exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos (half_pos dp) 5)
      (pow_le_pow_left₀ (half_pos dp).le lo _)).trans_eq (by rw [div_pow]; ring)
  have mid := linear (p-c) v (c-p) (3/dist x p^5 - 3/dist c p^5)
  have last := linear (p-c) v (x-c) (3/dist x p^5)
  rw [← dist_eq_norm p c,dist_comm p c,← dist_eq_norm c p] at mid
  rw [← dist_eq_norm p c,dist_comm p c,← dist_eq_norm x c,Metric.mem_sphere.mp on] at last
  rw [expansion,rate,far rp wide]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) last).trans
  apply (add_le_add (add_le_add le_rfl mid) le_rfl).trans
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ 48*R/dist c p^4 * ‖v‖ +
        960*R/dist c p^6 * dist c p * dist c p * ‖v‖ +
        96/dist c p^5 * dist c p * R * ‖v‖ := by gcongr
    _ = _ := by field_simp; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExterior
