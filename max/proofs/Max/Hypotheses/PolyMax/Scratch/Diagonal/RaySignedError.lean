import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPlan

/-! # Many-pair first-jet bounds with local radii

Each edge uses its own nearer distance. The common radius need only
control the displacements tested in the Jacobian. A path between
paired sites may pass directly through the observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError

open Electrostatics Conditioned.WeakSite RaySignedPlan Finset
set_option autoImplicit false
noncomputable section

variable {n h : ℕ} {p : Fin n → Space} {x v a b : Space} {r : ℝ}

theorem pair (ha : x ≠ a) (hb : x ≠ b) (s : ℝ) (small : ‖v‖ ≤ min (dist x a) (dist x b)) :
    let u := |s| * dist a b / min (dist x a) (dist x b) ^ 3
    ‖source s (x-a) - source s (x-b)‖ ≤ 8 * u ∧
    ‖derivative s (x-a) v - derivative s (x-b) v‖ ≤ 24 * u := by
  dsimp only
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at *
  rcases le_total ‖x-a‖ ‖x-b‖ with e|e
  · rw [min_eq_left e] at small ⊢
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    rw [norm_sub_rev,norm_sub_rev (derivative s (x-a) v),
      show a-b = x-b-(x-a) by abel]
    exact ⟨RayDipoleTerm.upper s pos e,RayDipoleKernel.difference s pos e small⟩
  rw [min_eq_right e] at small ⊢
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  rw [norm_sub_rev a b,show b-a = x-a-(x-b) by abel]
  exact ⟨RayDipoleTerm.upper s pos e,RayDipoleKernel.difference s pos e small⟩

theorem force (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (T : Plan n h) :
    ‖field p (add q T) x - field p q x‖ ≤ 8 * toll p T x := by
  rw [forces,toll,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun j _ =>
    (pair (v := 0) (off _) (off _) _ (by rw [norm_zero]; positivity)).1)

theorem matrix (rp : 0 < r) (gap : ∀ i, r ≤ dist x (p i)) (q : Fin n → ℝ)
    (T : Plan n h) (small : ‖v‖ ≤ r) :
    ‖fderiv ℝ (field p (add q T)) x v - fderiv ℝ (field p q) x v‖ ≤ 24 * toll p T x := by
  have off (i) := dist_pos.mp (rp.trans_le (gap i))
  rw [matrices off,toll,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun j _ =>
    (pair (off _) (off _) _ (small.trans (le_min (gap _) (gap _)))).2)

theorem operator (rp : 0 < r) (gap : ∀ i, r ≤ dist x (p i)) (q : Fin n → ℝ)
    (T : Plan n h) :
    ‖fderiv ℝ (field p (add q T)) x - fderiv ℝ (field p q) x‖ * r ≤ 24 * toll p T x :=
  RaySignedMenu.norm_bound rp fun _ small => matrix rp gap q T small

theorem radial (rp : 0 < r) (gap : ∀ i, r ≤ dist x (p i)) (q : Fin n → ℝ)
    (T : Plan n h) (small : ‖v‖ ≤ r) (k : ℝ) :
    ‖fderiv ℝ (field p (add q T)) x v - k • field p (add q T) x‖ ≤
    ‖fderiv ℝ (field p q) x v - k • field p q x‖ + (24 + 8 * |k|) * toll p T x := by
  have off (i) := dist_pos.mp (rp.trans_le (gap i))
  have g := mul_le_mul_of_nonneg_left (force off q T) (abs_nonneg k)
  refine (norm_le_norm_sub_add _
    (fderiv ℝ (field p q) x v - k • field p q x)).trans ?_
  rw [sub_sub_sub_comm,← smul_sub,add_comm,add_mul]
  apply add_le_add le_rfl
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (matrix rp gap q T small) (g.trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError
