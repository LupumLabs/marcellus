import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Filling isolated holes in locally bounded analytic functions -/

namespace Max.Hypotheses.PolyMax.ComplexRoots.Removal

open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {f : ℂ → ℂ} {z : ℂ}

def fill (f : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) f

theorem fill_eq (h : ContinuousAt f z) : fill f z = f z :=
  (continuousWithinAt_compl_self.mpr h).tendsto.limUnder_eq

theorem remove (good : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ f w)
    {B : ℝ} (bound : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ B) :
    AnalyticAt ℂ (fill f) z ∧ Tendsto f (𝓝[≠] z) (𝓝 (fill f z)) := by
  have lim : Tendsto f (𝓝[≠] z) (𝓝 (fill f z)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      (good.mono fun _ h => h.differentiableAt)
    refine ⟨B + ‖f z‖,?_⟩
    change ∀ᶠ w in 𝓝[≠] z, ‖f w - f z‖ ≤ _
    exact bound.mono fun w hw => (norm_sub_le _ _).trans (add_le_add_left hw _)
  have cont : ContinuousAt (fill f) z :=
    continuousWithinAt_compl_self.mp (lim.congr' (good.mono fun _ h => (fill_eq h.continuousAt).symm))
  refine ⟨Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ cont,lim⟩
  filter_upwards [good] with w hw
  have ev : fill f =ᶠ[𝓝 w] f :=
    hw.eventually_analyticAt.mono fun _ h => fill_eq h.continuousAt
  exact ev.differentiableAt_iff.mpr hw.differentiableAt

end
end Max.Hypotheses.PolyMax.ComplexRoots.Removal
