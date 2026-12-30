import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetHolomorphic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Height variation after many critical contacts

If a scalar function is holomorphic on a disk of radius 6ρ, each
distinct critical abscissa in the inner disk of radius ρ costs
a factor of two in the variation on that disk. No coefficient
at the center and no derivative lower bound at a contact are needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscComplex

open Complex Metric Set

set_option autoImplicit false
noncomputable section

variable {f : ℂ → ℂ} {ρ M : ℝ} {T : Finset ℂ}

theorem slope (rp : 0 < ρ) (hol : ∀ z : ℂ, ‖z‖ ≤ 6*ρ → DifferentiableAt ℂ f z)
    (cap : ∀ z : ℂ, ‖z‖ ≤ 6*ρ → ‖f z‖ ≤ M)
    (near : ∀ z ∈ T, ‖z‖ ≤ ρ) (flat : ∀ z ∈ T, deriv f z = 0)
    {y : ℂ} (inside : ‖y‖ ≤ ρ) :
    2^T.card * ‖deriv f y‖ ≤ M/ρ := by
  have smooth : DifferentiableOn ℂ f (closedBall 0 (6*ρ)) := fun z hz =>
    (hol z (by simpa using hz)).differentiableWithinAt
  have reg : DifferentiableOn ℂ (deriv f) (closedBall 0 (5*ρ)) := by
    intro z hz
    have hi : z ∈ ball (0:ℂ) (6*ρ) :=
      closedBall_subset_ball (by linarith : 5*ρ < 6*ρ) hz
    exact (smooth.analyticAt (closedBall_mem_nhds_of_mem hi)).deriv.differentiableAt
      |>.differentiableWithinAt
  refine BranchJetHolomorphic.shrink rp reg ?_ near flat inside
  intro z hz
  have sub : closedBall z ρ ⊆ closedBall (0:ℂ) (6*ρ) := by
    intro u hu
    apply mem_closedBall.mpr
    exact (dist_triangle u z 0).trans (by
      linarith only [mem_sphere.mp hz,mem_closedBall.mp hu])
  exact norm_deriv_le_of_forall_mem_sphere_norm_le rp
    ((smooth.mono sub).diffContOnCl_ball (Subset.refl _)) fun x hx =>
    cap x (by simpa using sub (sphere_subset_closedBall hx))

theorem variation (rp : 0 < ρ) (hol : ∀ z : ℂ, ‖z‖ ≤ 6*ρ → DifferentiableAt ℂ f z)
    (cap : ∀ z : ℂ, ‖z‖ ≤ 6*ρ → ‖f z‖ ≤ M)
    (near : ∀ z ∈ T, ‖z‖ ≤ ρ) (flat : ∀ z ∈ T, deriv f z = 0)
    {a b : ℂ} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :
    2^T.card * ‖f b - f a‖ ≤ 2*M := by
  let K := M/ρ/2^T.card
  have nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (cap 0 (by rw [norm_zero]; positivity))
  have reg (z) (hz : z ∈ closedBall (0:ℂ) ρ) : DifferentiableAt ℂ f z :=
    hol z ((show ‖z‖ ≤ ρ by simpa using hz).trans (by linarith))
  have bd (z) (hz : z ∈ closedBall (0:ℂ) ρ) : ‖deriv f z‖ ≤ K :=
    (le_div_iff₀' (by positivity)).mpr (slope rp hol cap near flat (by simpa using hz))
  have ok := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le reg bd
    (by simpa using ha : a ∈ closedBall 0 ρ) (by simpa using hb : b ∈ closedBall 0 ρ)
  have sep : ‖b-a‖ ≤ 2*ρ := (norm_sub_le b a).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left
    (ok.trans (mul_le_mul_of_nonneg_left sep (by unfold K; positivity)))
    (by positivity)).trans_eq ?_
  unfold K
  field_simp

theorem maximum (rp : 0 < ρ) (hol : ∀ z : ℂ, ‖z‖ ≤ 6*ρ → DifferentiableAt ℂ f z) :
    ∃ z : ℂ, ‖z‖ ≤ 6*ρ ∧ ∀ w : ℂ, ‖w‖ ≤ 6*ρ → ‖f w‖ ≤ ‖f z‖ := by
  have c : ContinuousOn (fun z => ‖f z‖) (closedBall 0 (6*ρ)) := fun z hz =>
    (hol z (by simpa using hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,h⟩ := (isCompact_closedBall (0:ℂ) (6*ρ)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by positivity)⟩ c
  exact ⟨z,by simpa using hz,fun _ hw => h (by simpa using hw)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscComplex
