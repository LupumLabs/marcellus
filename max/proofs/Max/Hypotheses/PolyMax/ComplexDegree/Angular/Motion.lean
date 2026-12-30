import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Direction

/-! # Uniform angular control under a change of position -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {x z y a b : Space} {δ : ℝ}

/-- The center costs nothing. The motion is measured at the two endpoints. -/
theorem cosine_motion (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (za : z ≠ a) (zb : z ≠ b) (hd : 0 ≤ δ)
    (small : (dist x z * dist a b)^2 ≤
      δ^2 * ((dist x a * dist z b) * (dist x b * dist z a))) (y : Space) :
    |cosine x y a b - cosine z y a b| ≤ δ := by
  have size : ‖direction y a b‖ ≤ 1 := by
    by_cases ha : y = a
    · simp [ha,direction,length]
    by_cases hb : y = b
    · simp [hb,direction,length]
    exact (unit ab ha hb).le
  have l := loss_le xa xb za zb (δ := δ^2/4) (by linarith only [small])
  have displacement : ‖direction x a b - direction z a b‖ ≤ δ := by
    apply le_of_sq_le_sq _ hd
    rw [norm_sub_sq_real,unit ab xa xb,unit ab za zb,direction_inner ab]
    linarith only [l]
  rw [← direction_inner ab,← direction_inner ab,← inner_sub_left,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul displacement size
    (norm_nonneg _) hd).trans_eq (mul_one _))

/-- A common distance floor and a diameter bound suffice for the two endpoints. -/
theorem cosine_motion_of_gap {M : ℝ} (ab : a ≠ b) (hm : 0 < M)
    (xa : 1/M ≤ dist x a) (xb : 1/M ≤ dist x b)
    (za : 1/M ≤ dist z a) (zb : 1/M ≤ dist z b)
    (diam : dist a b ≤ M) (near : dist x z ≤ 1/M^10) (y : Space) :
    |cosine x y a b - cosine z y a b| ≤ 1/M^7 := by
  have pos : 0 < 1/M := by positivity
  refine cosine_motion ab (dist_pos.mp (pos.trans_le xa)) (dist_pos.mp (pos.trans_le xb))
    (dist_pos.mp (pos.trans_le za)) (dist_pos.mp (pos.trans_le zb)) (by positivity) ?_ y
  calc
    _ ≤ (1/M^10 * M)^2 := by gcongr
    _ = (1/M^7)^2 * (1/M * (1/M) * (1/M * (1/M))) := by field_simp
    _ ≤ _ := by gcongr

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
