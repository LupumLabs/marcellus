import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth approximation of first derivatives on compact sets in the physical plane. -/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Convolution Topology

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.GluedInclusion

noncomputable section

private theorem exists_compact_test {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ f : ℂ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      EqOn (fderiv ℝ f) (fderiv ℝ φ) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let χ : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr, lt_add_one r⟩
  refine ⟨χ * φ, χ.contDiff.mul hφ, χ.hasCompactSupport.mul_right, ?_⟩
  intro z hz
  apply Filter.EventuallyEq.fderiv_eq
  have hz' : z ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact (hR z hz).trans_lt (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)
  filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
  have hw' : w ∈ closedBall (0 : ℂ) χ.rIn := ball_subset_closedBall hw
  simp only [Pi.mul_apply, χ.one_of_mem_closedBall hw', one_mul]

private theorem precompR_lsmul :
    (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR ℂ =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ)) := by
  ext a b
  rfl

private theorem exists_contDiff_two_fderiv_dist_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℝ, ContDiff ℝ 2 g ∧ ∀ z ∈ K, dist (fderiv ℝ g z) (fderiv ℝ φ z) ≤ ε := by
  obtain ⟨f, hf, hfs, hEq⟩ := exists_compact_test hφ hK
  have hdf := hf.continuous_fderiv one_ne_zero
  have hu := hK.cthickening (r := 1) |>.uniformContinuousOn_of_continuous hdf.continuousOn
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let a := min 1 δ
  have ha : 0 < a := lt_min one_pos hδ
  let b : ContDiffBump (0 : ℂ) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let g : ℂ → ℝ := b.normed volume ⋆[lsmul ℝ ℝ, volume] f
  refine ⟨g, b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
    hf.continuous.locallyIntegrable, ?_⟩
  intro z hz
  have hd : fderiv ℝ g z = (b.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f) z := by
    have hc := hfs.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
      (b.continuous_normed (μ := volume)).locallyIntegrable hf z
    simpa only [g, precompR_lsmul] using hc.fderiv
  rw [hd, ← hEq hz]
  apply b.dist_normed_convolution_le hdf.aestronglyMeasurable
  intro w hw
  have hw' : dist w z < min 1 δ := hw
  exact (hnear w (mem_cthickening_of_dist_le _ z _ _ hz (hw'.trans_le (min_le_left _ _)).le)
    z (self_subset_cthickening _ hz) (hw'.trans_le (min_le_right _ _))).le

/-- Globally C² scalar potentials approximate the first derivative of a globally C¹
potential uniformly on any compact part of the plane. -/
theorem exists_test_approximation {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ g : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 2 (g n)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ φ) atTop K := by
  have happrox (n : ℕ) := exists_contDiff_two_fderiv_dist_le hφ hK
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg hd using happrox
  refine ⟨g, hg, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact (hd n z hz).trans_lt hn

/-- Uniform convergence of first derivatives on the image of the integration domain
passes to integral pairings with a continuous direction field under an integrable bound. -/
theorem tendsto_integral_fderiv_apply {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α}
    {φ : ℂ → ℝ} {g : ℕ → ℂ → ℝ} {K : Set ℂ}
    (hg : ∀ n, ContDiff ℝ 1 (g n))
    (hconv : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ φ) atTop K)
    {p v : α → ℂ} (hp : Continuous p) (hv : Continuous v) (hK : ∀ᵐ x ∂μ, p x ∈ K)
    (hb : Integrable (fun x => (‖fderiv ℝ φ (p x)‖ + 1) * ‖v x‖) μ) :
    Tendsto (fun n => ∫ x, fderiv ℝ (g n) (p x) (v x) ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ (p x) (v x) ∂μ)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
  · refine Eventually.of_forall fun n => ?_
    have hEval : Continuous (fun q : (ℂ →L[ℝ] ℝ) × ℂ => q.1 q.2) := by fun_prop
    exact (hEval.comp
      ((((hg n).continuous_fderiv one_ne_zero).comp hp).prodMk hv)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one] with n hn
    filter_upwards [hK] with x hx
    refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have he : ‖fderiv ℝ (g n) (p x) - fderiv ℝ φ (p x)‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hn _ hx
    calc
      ‖fderiv ℝ (g n) (p x)‖ ≤ ‖fderiv ℝ φ (p x)‖ +
          ‖fderiv ℝ (g n) (p x) - fderiv ℝ φ (p x)‖ := norm_le_insert' _ _
      _ ≤ _ := add_le_add_right he.le _
  · filter_upwards [hK] with x hx
    exact ((ContinuousLinearMap.apply ℝ ℝ (v x)).continuous.tendsto _).comp (hconv.tendsto_at hx)

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.GluedInclusion
