import Max.Hypotheses.PolyMax.Energy.Newton
import Max.Hypotheses.PolyMax.Energy.Weighted.Comparison
import Max.Hypotheses.PolyMax.Energy.Weighted.Source

/-! # Newton representation from a compact flux law

Testing against the smooth kernels is legitimate by the weighted
identity. The bound and zero linear density hold at every point where
the inverse-distance integral is finite.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Filter Topology MeasureTheory Laplacian Metric
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M : ℝ} {f g : Space → ℝ} {x : Space}

theorem Flux.Law.kernel_test (h : Flux.Law p m M f g) (x : Space) {ε : ℝ} (hε : 0 < ε) :
    (∫ y, g y * Newton.kernel x ε y) =
      (∫ y, f y * (Δ (Newton.kernel x ε)) y) + 4 * π * ∑ i, m i * Newton.kernel x ε (p i) := by
  simpa only [mul_zero, sub_zero] using h.weighted
    (Flux.weight_of_smooth p (Newton.smooth x hε) (Newton.nonneg x ε)
      (Newton.far x hε) (Newton.deriv_far x hε))
    (Newton.integrable_laplacian h.locallyIntegrable h.decay x hε)

theorem Flux.Law.representation (h : Flux.Law p m M f g) (away : ∀ i, x ≠ p i) :
    Integrable (fun y => g y / dist x y) ∧
    (∫ y, g y / dist x y) = 4 * π * ((∑ i, m i / dist x (p i)) - f x) :=
  Newton.representation away (h.continuous x away) h.locallyIntegrable h.decay h.integrable h.nonneg
    (fun _ he => h.kernel_test x he)

namespace Newton

private theorem mass_le (nn : ∀ y, 0 ≤ g y) {r : ℝ} :
    (closedBall x r).indicator (fun y => g y / r) ≤ᵐ[volume] fun y => g y / dist x y := by
  filter_upwards [volume.ae_ne x] with y hy
  by_cases hx : y ∈ closedBall x r
  · rw [Set.indicator_of_mem hx]
    exact div_le_div_of_nonneg_left (nn _) (dist_pos.mpr hy.symm)
      (by simpa [mem_closedBall, dist_comm] using hx)
  rw [Set.indicator_of_notMem hx]
  exact div_nonneg (nn _) dist_nonneg

theorem ball_le (ig : Integrable g) (nn : ∀ y, 0 ≤ g y)
    (h : Integrable (fun y => g y / dist x y)) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall x r, g y) ≤ r * ∫ y, g y / dist x y := by
  rw [mul_comm, ← div_le_iff₀ hr, ← integral_div, ← integral_indicator measurableSet_closedBall]
  exact integral_mono_ae ((ig.div_const r).indicator measurableSet_closedBall) h (mass_le nn)

theorem zero_linear_density (ig : Integrable g) (nn : ∀ y, 0 ≤ g y)
    (h : Integrable (fun y => g y / dist x y)) :
    Tendsto (fun r => (∫ y in closedBall x r, g y) / r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let F (r : ℝ) := (closedBall x r).indicator (fun y => g y / r)
  have lim : Tendsto (fun r => ∫ y, F r y) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ h ?_
    · exact Eventually.of_forall fun r =>
        ((ig.div_const r).indicator measurableSet_closedBall).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [mass_le (x := x) (r := r) nn] with y hy
      have pos : 0 ≤ F r y := Set.indicator_nonneg
        (fun z _ => div_nonneg (nn _) (show 0 < r from hr).le) y
      rwa [Real.norm_of_nonneg pos]
    filter_upwards [volume.ae_ne x] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [(gt_mem_nhds (dist_pos.mpr hy) : ∀ᶠ r in 𝓝 0, r < dist y x).filter_mono
      nhdsWithin_le_nhds] with r hr
    exact (Set.indicator_of_notMem (mt mem_closedBall.mp hr.not_ge) _).symm
  simpa only [F, integral_indicator measurableSet_closedBall, integral_div, integral_zero] using lim

end Newton

theorem Flux.Law.ball_le (h : Flux.Law p m M f g) (away : ∀ i, x ≠ p i) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall x r, g y) ≤ r * (4 * π * ((∑ i, m i / dist x (p i)) - f x)) := by
  obtain ⟨hi, eq⟩ := h.representation away
  rw [← eq]
  exact Newton.ball_le h.integrable h.nonneg hi hr

end
end Max.Hypotheses.PolyMax.Energy
