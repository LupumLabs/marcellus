import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeLocal

/-! # Radius from two derivatives at the centre

The unsigned slope and the central jet determine a dyadic comparison
radius. Throughout it the field values of all critical positions are
strictly exposed. The charge bound is independent of the dyadic level
and in particular does not shrink the radius as the field tends to zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeBall

open Electrostatics Conditioned Resolution Resolution.SplitScale
open Resolution.BranchCuspImplicit RayExposeFrame RayExposeLocal Metric
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c x : Space} {C : ℝ} {M : Model}

structure Fits (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (L : ℕ) (C : ℝ) (M : Model) : Prop where
  linear : 4 * ‖J p q c - M.A‖ ≤ M.α * ‖M.A‖
  second : 4 * ‖H p q c - M.K‖ ≤ M.b
  width : slope p q c ≤ 2^L * (M.α * ‖M.A‖)
  rise : 4 * C * slope p q c ≤ 2^L * (gap p c * M.b)

theorem region (active : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (control : BranchCuspBounds.Control p q c L C) (h : Fits p q c L C M) :
    Region p q (closedBall c (reach p c L)) M := by
  have close (x) (hx : x ∈ closedBall c (reach p c L)) : dist c x ≤ reach p c L := by
    rw [dist_comm]
    exact hx
  refine ⟨convex_closedBall ..,fun x hx => off_near off
    (show dist c x ≤ 2 * reach p c L by linarith only [close x hx,reach_pos off L]),?_⟩
  intro x hx
  have near := close x hx
  have rp : 0 < (2:ℝ)^L := by positivity
  constructor
  · have change : 2^L * ‖J p q x - J p q c‖ ≤ slope p q c / 4 :=
      RayTaylor.slope_change active off near
    have low : 4 * ‖J p q x - J p q c‖ ≤ M.α * ‖M.A‖ := by
      apply le_of_mul_le_mul_left _ rp
      linarith only [change,h.width]
    linarith only [norm_sub_le_norm_sub_add_norm_sub (J p q x) (J p q c) M.A,low,h.linear]
  have gp := gap_pos off
  have low : 4 * ‖H p q x - H p q c‖ ≤ M.b := by
    apply le_of_mul_le_mul_left _ (mul_pos rp gp)
    linarith only [control.changeH x near,h.rise]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (H p q x) (H p q c) M.K,low,h.second]

theorem uniform :
    ∃ K : ℝ, ∀ {N : ℕ} [NeZero N] {u : Fin N → Space} {w : Fin N → ℝ}
      {x : Space} {k : ℕ} {D : Model},
      (∃ i, w i ≠ 0) → (∀ i, x ≠ u i) → Fits u w x k K D →
        Region u w (closedBall x (reach u x k)) D := by
  obtain ⟨K,ctl⟩ := BranchCuspBounds.uniform
  exact ⟨K,fun active off => region active off (ctl active off _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeBall
