import Max.Hypotheses.PolyMax.Energy.Flux.Scale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing a compact test through an inverse-distance limit

Only the support of the Laplacian matters. On that compact set, away
from zero, the scaled samples approach the pole or escape uniformly.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian

set_option autoImplicit false
noncomputable section

variable {K : Set Space} {c : Space} {ψ f : Space → ℝ} {m : ℝ}

theorem near (compact : IsCompact K) (nz : 0 ∉ K)
    (S : Set Space) (hS : S ∈ 𝓝[≠] c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ K, c + r • y ∈ S := by
  have h := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[≠] c, x ∈ S from hS)
  have unif : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ K, c + r • y ≠ c → c + r • y ∈ S := by
    apply compact.eventually_forall_of_forall_eventually
    intro y _
    have lim : Tendsto (fun z : ℝ × Space => c + z.1 • z.2) (𝓝 (0,y)) (𝓝 c) := by
      simpa using (show Continuous (fun z : ℝ × Space => c + z.1 • z.2) by fun_prop).tendsto (0,y)
    exact lim.eventually h
  filter_upwards [unif.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr pos
  intro y hy
  apply hr y hy
  have yr : y ≠ 0 := by rintro rfl; exact nz hy
  simpa using smul_ne_zero (show 0 < r from pos).ne' yr

theorem far (compact : IsCompact K) (nz : 0 ∉ K)
    (S : Set Space) (hS : S ∈ cocompact Space) :
    ∀ᶠ r : ℝ in atTop, ∀ y ∈ K, (0:Space) + r • y ∈ S := by
  obtain ⟨L, closed, sub⟩ := mem_cocompact.mp hS
  rcases K.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨z, hz, least⟩ := compact.exists_isMinOn ne continuous_norm.continuousOn
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; exact nz hz)
  obtain ⟨C, bound⟩ := closed.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  filter_upwards [eventually_gt_atTop (C / ‖z‖), eventually_gt_atTop 0] with r large hr y hy
  apply sub
  intro bad
  have small := bound _ bad
  simp only [id, zero_add, norm_smul, Real.norm_of_nonneg hr.le] at small
  exact (lt_of_lt_of_le ((div_lt_iff₀ pos).mp large)
    (mul_le_mul_of_nonneg_left (least hy) hr.le)).not_ge small

/-- Uniform convergence on a moving annulus gives convergence of rescaled
tests and eventual absolute integrability. -/
theorem annular_limit {l : Filter ℝ} [l.IsCountablyGenerated] {L : Filter Space}
    {A g : Space → ℝ} (meas : Measurable A) (lim : Tendsto A L (𝓝 m))
    (ig : Integrable g)
    (zero : ∀ y ∉ K, g y = 0)
    (reach : ∀ S ∈ L, ∀ᶠ r in l, ∀ y ∈ K, c + r • y ∈ S) :
    Tendsto (fun r => ∫ y, A (c + r • y) * g y) l (𝓝 (m * ∫ y, g y)) ∧
    ∀ᶠ r in l, Integrable (fun y => A (c + r • y) * g y) := by
  let F (r : ℝ) (y : Space) := A (c + r • y) * g y
  have fm (r : ℝ) : AEStronglyMeasurable (F r) volume :=
    (meas.comp (show Continuous (fun y => c + r • y) by fun_prop).measurable).aestronglyMeasurable.mul
      ig.aestronglyMeasurable
  have bd : ∀ᶠ r in l, ∀ᵐ y, ‖F r y‖ ≤ (‖m‖ + 1) * ‖g y‖ := by
    have bd := lim.norm.eventually (gt_mem_nhds (show ‖m‖ < ‖m‖ + 1 by linarith))
    filter_upwards [reach _ bd] with r hr
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ K
    · dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hr y hy)) (norm_nonneg _)
    simp [F, zero y hy]
  have bound := ig.norm.const_mul (‖m‖ + 1)
  constructor
  · rw [← integral_const_mul]
    apply tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fm) bd bound
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ K
    · have h : Tendsto (fun r : ℝ => c + r • y) l L :=
        tendsto_def.mpr fun S hS => (reach S hS).mono fun _ good => good y hy
      exact (lim.comp h).mul_const (g y)
    simp [F, zero y hy, tendsto_const_nhds]
  · exact bd.mono fun r h => bound.mono' (fm r) h

private theorem laplacian_zero (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) :
    0 ∉ tsupport (Δ ψ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  have eq := InnerProductSpace.laplacian_congr_nhds (f₁ := ψ)
    (f₂ := fun _ => (1:ℝ)) one
  rwa [InnerProductSpace.laplacian_const] at eq

private theorem scaled_limit {l : Filter ℝ} [l.IsCountablyGenerated] {L : Filter Space}
    (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (meas : Measurable f) (lim : Tendsto (fun x => dist x c * f x) L (𝓝 m))
    (positive : ∀ᶠ r in l, 0 < r)
    (reach : ∀ K : Set Space, IsCompact K → 0 ∉ K →
      ∀ S ∈ L, ∀ᶠ r in l, ∀ y ∈ K, c + r • y ∈ S) :
    Tendsto (fun r => ∫ x, f x * (Δ (bump ψ c r)) x) l
      (𝓝 (m * ∫ y : Space, ‖y‖⁻¹ * (Δ ψ) y)) ∧
    ∀ᶠ r in l, Integrable (fun x => f x * (Δ (bump ψ c r)) x) := by
  let K := tsupport (Δ ψ)
  have cl : Continuous (Δ ψ) :=
    continuous_iff_continuousAt.mpr fun _ => Ratio.laplacian_continuousAt smooth.contDiffAt
  have ck : IsCompact K :=
    IsCompact.of_isClosed_subset compact (isClosed_tsupport _) (Ratio.laplacian_support ψ)
  have nz : 0 ∉ K := laplacian_zero one
  have neq {y} (hy : y ∈ K) : y ≠ 0 := by rintro rfl; exact nz hy
  have zero {y} (hy : y ∉ K) : (Δ ψ) y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
  let g (y : Space) := ‖y‖⁻¹ * (Δ ψ) y
  have ig : Integrable g := by
    have ic := Ratio.integrable_test_mul (f := fun y : Space => ‖y‖⁻¹) ck cl
      (fun _ hy => continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr (neq hy)))
    simpa only [g, mul_comm] using ic
  let F (r : ℝ) (y : Space) := dist (c + r • y) c * f (c + r • y) * g y
  have eq (r : ℝ) (hr : 0 < r) :
      F r = fun y => r * f (c + r • y) * (Δ ψ) y := by
    funext y
    by_cases hy : y = 0
    · simp [F, g, hy, zero nz]
    dsimp only [F, g]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have := norm_ne_zero_iff.mpr hy
    field_simp
  have mA := (show Measurable (fun x : Space => dist x c) by fun_prop).mul meas
  obtain ⟨conv, int⟩ := annular_limit (K := K) mA lim ig
    (fun _ hy => by simp [g, zero hy]) (reach K ck nz)
  constructor
  · apply conv.congr'
    filter_upwards [positive] with r hr
    change (∫ y, F r y) = _
    rw [eq r hr, test_bump smooth _ _ hr]
  · filter_upwards [positive, int] with r hr h
    apply integrable_test_bump smooth f c hr
    rwa [← eq r hr]

theorem test_near (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (meas : Measurable f) (lim : Tendsto (fun x => dist x c * f x) (𝓝[≠] c) (𝓝 m)) :
    Tendsto (fun r => ∫ x, f x * (Δ (bump ψ c r)) x) (𝓝[>] 0)
      (𝓝 (m * ∫ y : Space, ‖y‖⁻¹ * (Δ ψ) y)) ∧
    ∀ᶠ r in (𝓝[>] 0), Integrable (fun x => f x * (Δ (bump ψ c r)) x) :=
  scaled_limit smooth compact one meas lim self_mem_nhdsWithin fun _ => near

theorem test_far (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (meas : Measurable f) (lim : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 m)) :
    Tendsto (fun r => ∫ x, f x * (Δ (bump ψ 0 r)) x) atTop
      (𝓝 (m * ∫ y : Space, ‖y‖⁻¹ * (Δ ψ) y)) ∧
    ∀ᶠ r in atTop, Integrable (fun x => f x * (Δ (bump ψ 0 r)) x) :=
  scaled_limit smooth compact one meas lim (eventually_gt_atTop 0) fun _ => far

end
end Max.Hypotheses.PolyMax.Energy.Flux
