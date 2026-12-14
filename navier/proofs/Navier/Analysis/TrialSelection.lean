import Navier.Analysis.ReducedCurvature
import Navier.Analysis.TrialAttainment
import Navier.Analysis.TrialBranch

/-!
# Selecting one oriented peak branch

A fixed unit trial above its complement cap orients the top line by positive
overlap. Pointwise choices with this sign give a differentiable eigenvector
on a neighborhood of every time covered by the trial data.
-/

namespace Navier.Analysis

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Select a single normalized branch for the given least upper form bound.
The neighborhood hypotheses give ordinary derivatives also at endpoints. -/
theorem trial_selection [CompleteSpace E] {M : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {w : E}
    {c : ℝ} {J : Set ℝ} (unit : ‖w‖ = 1)
    (edge : ∀ t a, (∀ x : E, ⟪x, M t x⟫_ℝ ≤ a * ‖x‖ ^ 2) → μ t ≤ a)
    (bound : ∀ t (x : E), ⟪x, M t x⟫_ℝ ≤ μ t * ‖x‖ ^ 2)
    (data : ∀ t ∈ J, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ M s ∧ (M s).toLinearMap.IsSymmetric ∧
      (∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, M s x⟫_ℝ ≤ c * ‖x‖ ^ 2) ∧ c < ⟪w, M s w⟫_ℝ) :
    ∃ v : ℝ → E, ∀ t ∈ J, (∀ᶠ s in 𝓝 t, ReducedCurvature.EigenpairAt M v μ s) ∧
      0 < ⟪w, v t⟫_ℝ := by
  classical
  let good (s : ℝ) := DifferentiableAt ℝ M s ∧ (M s).toLinearMap.IsSymmetric ∧
    (∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, M s x⟫_ℝ ≤ c * ‖x‖ ^ 2) ∧ c < ⟪w, M s w⟫_ℝ
  have select (s : ℝ) : ∃ y : E, good s →
      ‖y‖ = 1 ∧ M s y = μ s • y ∧ c < μ s ∧ 0 < ⟪w, y⟫_ℝ := by
    by_cases hs : good s
    · obtain ⟨_, sym, cap, above⟩ := hs
      obtain ⟨a, y, norm, eig, high, upper⟩ := trial_gap_attainment sym cap unit above
      have eq : a = μ s := by
        have h := bound s y
        rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, norm, one_pow,
          mul_one, mul_one] at h
        exact le_antisymm h (edge s a upper)
      subst a
      have gap := above.trans_le high
      have ne : ⟪w, y⟫_ℝ ≠ 0 := by
        intro h
        have bad := cap y h
        rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, norm, one_pow,
          mul_one, mul_one] at bad
        exact gap.not_ge bad
      rcases lt_or_gt_of_ne ne with neg | pos
      · exact ⟨-y, fun _ => ⟨(norm_neg _).trans norm, by rw [map_neg, eig, smul_neg],
          gap, by rw [inner_neg_right]; exact neg_pos.mpr neg⟩⟩
      exact ⟨y, fun _ => ⟨norm, eig, gap, pos⟩⟩
    exact ⟨0, fun h => (hs h).elim⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice select
  refine ⟨v, fun t ht => ⟨?_, (hv t (data t ht).self_of_nhds).2.2.2⟩⟩
  filter_upwards [(data t ht).eventually_nhds] with s hs
  obtain ⟨norm, eig, _, _⟩ := hv s hs.self_of_nhds
  obtain ⟨op, sym, _, _⟩ := hs.self_of_nhds
  refine ⟨op, trial_branch_differentiable (μ := μ) (w := w) (c := c) op ?_, sym, norm, eig⟩
  filter_upwards [hs] with r hr
  obtain ⟨nr, er, gap, pos⟩ := hv r hr
  exact ⟨hr.2.1, hr.2.2.1, nr, er, gap, pos, bound r⟩

end
end Navier.Analysis

/-- info: 'Navier.Analysis.trial_selection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_selection
