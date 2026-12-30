import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteError
import Max.Hypotheses.PolyMax.Resolution.SplitGain

/-! # Trapping a nondegenerate zero of a changed field

Only the original ball is prescribed. A strictly larger boundary
norm puts a minimum of the squared norm in its interior. Full
rank of the changed field there forces the minimum to be zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMinimum

open Electrostatics Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {r : ℝ}

theorem vanish (off : ∀ i, y ≠ p i) (reg : Function.Surjective (fderiv ℝ (field p q) y))
    (least : IsLocalMin (fun z => ‖field p q z‖ ^ 2) y) : field p q y = 0 := by
  obtain ⟨v,e⟩ := reg (field p q y)
  have hd : HasFDerivAt (field p q) (fderiv ℝ (field p q) y) y := by
    rw [fderiv_field off]
    exact (hasStrictFDerivAt_field off).hasFDerivAt
  have loc : IsLocalMin (fun z => inner ℝ (field p q z) (field p q z)) y := by
    simpa only [real_inner_self_eq_norm_sq] using least
  have zero := loc.hasFDerivAt_eq_zero (hd.inner ℝ hd)
  have eq := DFunLike.congr_fun zero v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,e,real_inner_self_eq_norm_sq,zero_apply] at eq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

theorem inside (rp : 0 < r)
    (off : ∀ y, dist x y ≤ r → ∀ i, y ≠ p i)
    (reg : ∀ y, dist x y ≤ r → Function.Bijective (fderiv ℝ (field p q) y))
    (edge : ∀ y, dist x y = r → ‖field p q x‖ < ‖field p q y‖) :
    ∃ y, dist x y < r ∧ Nondegenerate p q y := by
  have live (y) (hy : y ∈ closedBall x r) := off y (by rwa [dist_comm,← mem_closedBall])
  have ct : ContinuousOn (fun z => ‖field p q z‖ ^ 2) (closedBall x r) := by
    intro y hy
    have h := (hasStrictFDerivAt_field (q := q) (live y hy)).continuousAt
    exact (h.norm.pow 2).continuousWithinAt
  have cx := mem_closedBall_self rp.le (x := x)
  obtain ⟨y,hy,least⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,cx⟩ ct
  have near : dist x y < r := by
    have le : dist x y ≤ r := by rwa [dist_comm,← mem_closedBall]
    refine lt_of_le_of_ne le fun e => ?_
    exact (not_lt_of_ge (least cx)) (pow_lt_pow_left₀ (edge y e) (norm_nonneg _) (by decide))
  have nb : closedBall x r ∈ 𝓝 y :=
    mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball,dist_comm])) ball_subset_closedBall
  have loc : IsLocalMin (fun z => ‖field p q z‖ ^ 2) y := by
    filter_upwards [nb] with z hz
    exact least hz
  have good := reg y near.le
  exact ⟨y,near,⟨live y hy,vanish (live y hy) good.2 loc⟩,good⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMinimum
