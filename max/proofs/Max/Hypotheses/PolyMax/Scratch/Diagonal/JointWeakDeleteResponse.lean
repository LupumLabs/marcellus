import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTransfer
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipolePair

/-! # The actual central change controls the transported pair

For a charge s moved from b to a, write D for the norm of its
physical difference at x. With r the nearer radius, either the
transport costs at most 2D at scale r, or each of the two monopoles
costs at most 2D there. No charge ratio or separation is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResponse

open Electrostatics Conditioned.WeakSite RaySignedPair RayEuler

set_option autoImplicit false
noncomputable section

variable {x a b : Space}

theorem comparable (q : ℝ) (ha : x ≠ a) (hb : x ≠ b)
    (hi : 2 * dist x b ≤ 3 * dist x a) :
    |q| * dist a b ≤ 2 * ‖change q x a b‖ * dist x a ^ 3 := by
  have za : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
  have zb : 0 < ‖x-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  have h := RayDipolePair.product q za zb
  rw [show x-a-(x-b) = b-a by abel,← dist_eq_norm b a,dist_comm b a,
    ← dist_eq_norm x a,← dist_eq_norm x b] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  have price : dist x b ^ 3 ≤ 4 * dist x a ^ 3 := by
    linarith only [pow_le_pow_left₀ (by positivity) hi 3,
      pow_nonneg (dist_nonneg (x := x) (y := a)) 3]
  apply h.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price (by positivity))
    (sq_nonneg _)).trans_eq (by unfold change force; ring)

theorem spread (q : ℝ) (ha : x ≠ a) (hb : x ≠ b)
    (hi : 3 * dist x a ≤ 2 * dist x b) :
    |q| ≤ 2 * ‖change q x a b‖ * dist x a ^ 2 := by
  have lo := norm_sub_norm_le (force q x a) (force q x b)
  change ‖force q x a‖ - ‖force q x b‖ ≤ ‖change q x a b‖ at lo
  rw [force,force,norm_source _ (sub_ne_zero.mpr ha),
    norm_source _ (sub_ne_zero.mpr hb),← dist_eq_norm,← dist_eq_norm] at lo
  have ra := dist_pos.mpr ha
  have rb := dist_pos.mpr hb
  have cmp : 2 * dist x a ^ 2 ≤ dist x b ^ 2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hi 2,sq_nonneg (dist x a)]
  have low : 2 * (|q| / dist x b ^ 2) ≤ |q| / dist x a ^ 2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left cmp (abs_nonneg q)]
  rw [← div_le_iff₀ (by positivity)]
  linarith only [low,lo]

theorem pair (q : ℝ) (ha : x ≠ a) (hb : x ≠ b) :
    |q| * dist a b ≤ 2 * ‖change q x a b‖ * radius x a b ^ 3 ∨
      |q| ≤ 2 * ‖change q x a b‖ * radius x a b ^ 2 := by
  wlog le : dist x a ≤ dist x b generalizing a b
  · have h := this hb ha (le_of_not_ge le)
    rwa [dist_comm b a,change,norm_sub_rev,radius,min_comm] at h
  rw [radius,min_eq_left le]
  rcases le_total (2 * dist x b) (3 * dist x a) with hi|hi
  · exact Or.inl (comparable q ha hb hi)
  exact Or.inr (spread q ha hb hi)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteResponse
