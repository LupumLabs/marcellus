import Max.Hypotheses.PolyMax.Index.Physical.Cleared
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Compactifying the positive Coulomb field for the index formula

The cleared field is strictly outward beyond the sites. A smooth convex
interpolation with the identity changes it only in this region, so every
zero and its differential are preserved.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

/-- Replace an outward map by the identity near infinity, preserving its
zero set and its germ at each zero. -/
theorem compactify_outward {F : Space → Space} (smooth : ContDiff ℝ 2 F)
    {R : ℝ} (pos : 0 < R) (out : ∀ x, R ≤ ‖x‖ → 0 < inner ℝ x (F x)) :
    ∃ g : Space → Space, ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      (∀ x, g x = 0 ↔ F x = 0) ∧ ∀ x, F x = 0 → g =ᶠ[𝓝 x] F := by
  let b : ContDiffBump (0 : Space) := ⟨R, R + 1, pos, by linarith⟩
  let g := (b : Space → ℝ) • (F - id) + id
  have inside (x : Space) (hx : ‖x‖ < R) : g =ᶠ[𝓝 x] F := by
    have hmem : x ∈ Metric.ball (0 : Space) b.rIn := by
      rwa [Metric.mem_ball, dist_zero_right]
    filter_upwards [b.eventuallyEq_one_of_mem_ball hmem] with y hy
    change b y = 1 at hy
    simp [g, hy]
  have outside (x : Space) (hx : R ≤ ‖x‖) : 0 < inner ℝ x (g x) := by
    have hx' := out x hx
    have hn := sq_pos_of_pos (pos.trans_le hx)
    change 0 < inner ℝ x (b x • (F x - x) + x)
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    by_cases h : b x = 1
    · simpa [h] using hx'
    have lt : b x < 1 := lt_of_le_of_ne b.le_one h
    nlinarith [mul_nonneg (b.nonneg' x) hx'.le, mul_pos (sub_pos.mpr lt) hn]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · have hb : ContDiff ℝ 2 (b : Space → ℝ) := b.contDiff (n := 2)
    exact (hb.smul (smooth.sub contDiff_id)).add contDiff_id
  · rw [show g - id = (b : Space → ℝ) • (F - id) by unfold g; rw [add_sub_cancel_right]]
    exact b.hasCompactSupport.smul_right
  · intro x
    by_cases hx : ‖x‖ < R
    · rw [(inside x hx).eq_of_nhds]
    have hn := outside x (le_of_not_gt hx)
    have hf := out x (le_of_not_gt hx)
    exact iff_of_false (fun h => by simp [h] at hn) (fun h => by simp [h] at hf)
  · intro x hx
    apply inside
    by_contra! ge
    have h := out x ge
    simp [hx] at h

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}

theorem cleared_outward (hq : ∀ i, 0 < q i) (x : Space) (far : ∀ i, ‖p i‖ < ‖x‖) :
    0 < inner ℝ x (cleared p q x) := by
  have away : ∀ i, x ≠ p i := fun i e => (far i).ne (congrArg norm e.symm)
  have hx : 0 < ‖x‖ := (norm_nonneg _).trans_lt (far 0)
  rw [cleared_eq q away, real_inner_smul_right]
  apply mul_pos (factor_pos away)
  rw [field, inner_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, sq]
  refine mul_pos (div_pos (hq i) (pow_pos (dist_pos.mpr (away i)) _)) (sub_pos.mpr ?_)
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_lt
    (mul_lt_mul_of_pos_left (far i) hx)

/-- The positive point charges each become a zero of positive determinant.
All remaining zeros are exactly the physical equilibria, with their
differentials scaled by positive real factors. -/
theorem compactification (hp : Function.Injective p) (hq : ∀ i, 0 < q i) :
    ∃ g : Space → Space, ContDiff ℝ 2 g ∧ HasCompactSupport (g - id) ∧
      (∀ x, g x = 0 ↔ x ∈ Set.range p ∨ Equilibrium p q x) ∧
      (∀ i, 0 < (fderiv ℝ g (p i)).det) ∧
      ∀ x, Equilibrium p q x → ∃ c : ℝ, 0 < c ∧
        fderiv ℝ g x = c • fderiv ℝ (field p q) x := by
  let R := (∑ i, ‖p i‖) + 1
  have pos : 0 < R := by unfold R; positivity
  have far (x : Space) (hx : R ≤ ‖x‖) (i : Fin n) : ‖p i‖ < ‖x‖ := by
    have le : ‖p i‖ ≤ ∑ j, ‖p j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ i)
    exact (le.trans_lt (lt_add_one _)).trans_le hx
  obtain ⟨g, hg, hc, he, hnear⟩ := compactify_outward (contDiff_cleared p q) pos
    (fun x hx => cleared_outward hq x (far x hx))
  refine ⟨g, hg, hc, fun x => (he x).trans cleared_zero_iff, ?_, ?_⟩
  · intro i
    rw [(hnear _ (cleared_site p q i)).fderiv_eq]
    exact det_cleared_site_pos hp hq i
  · intro x hx
    refine ⟨_, factor_pos hx.1, ?_⟩
    rw [(hnear x (cleared_zero_iff.mpr (Or.inr hx))).fderiv_eq, cleared_deriv hx]

end
end Max.Hypotheses.PolyMax.Index
