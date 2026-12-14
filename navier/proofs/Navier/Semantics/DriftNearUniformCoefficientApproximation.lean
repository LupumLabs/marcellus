import Navier.Semantics.DriftNearUniformEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth coefficient approximation on the original physical time-depth slab. -/

namespace Navier.Semantics.DriftNearUniformCoefficientApproximation

open Set Filter MeasureTheory ContinuousLinearMap
open DriftNearUniformEnergy (prefixMeasure)
open scoped Topology ENNReal ContDiff Convolution

set_option autoImplicit false

noncomputable section

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure volume volume

private theorem exists_bounded_extension {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
    (ordered : κ ≤ B) (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc κ B) :
    ∃ F : ℝ × ℝ → ℝ, Measurable F ∧ (∀ p, F p ∈ Icc κ B) ∧
      F =ᵐ[prefixMeasure h T] Function.uncurry K := by
  classical
  let slab : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 h
  let G := measurable.mk (Function.uncurry K)
  let F := slab.piecewise (fun p => max κ (min B (G p))) (fun _ => κ)
  have slabMeasurable : MeasurableSet slab := measurableSet_Icc.prod measurableSet_Icc
  have clippedMeasurable : Measurable (fun p => max κ (min B (G p))) :=
    measurable_const.max (measurable_const.min measurable.measurable_mk)
  refine ⟨F, Measurable.piecewise slabMeasurable clippedMeasurable measurable_const, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ slab
    · simpa only [F, Set.piecewise, if_pos hp] using
        (show max κ (min B (G p)) ∈ Icc κ B from
          ⟨le_max_left _ _, max_le ordered (min_le_left _ _)⟩)
    · simp only [F, Set.piecewise, if_neg hp]
      exact ⟨le_rfl, ordered⟩
  · filter_upwards [measurable.ae_eq_mk, band, ae_restrict_mem slabMeasurable] with p original hp inside
    change K p.1 p.2 = G p at original
    have inSlab : p ∈ slab := inside
    simp only [F, Set.piecewise, if_pos inSlab, ← original, min_eq_right hp.2, max_eq_right hp.1]
    rfl

private def outerRadius (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private def bump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨outerRadius n / 2, outerRadius n, half_pos (by unfold outerRadius; positivity),
    half_lt_self (by unfold outerRadius; positivity)⟩

private theorem convolution_band {κ B : ℝ} {F : ℝ × ℝ → ℝ}
    (locallyIntegrable : LocallyIntegrable F volume) (band : ∀ p, F p ∈ Icc κ B)
    (φ : ContDiffBump (0 : ℝ × ℝ)) (p : ℝ × ℝ) :
    ((φ.normed volume) ⋆ F) p ∈ Icc κ B := by
  have bumpContinuous : Continuous (φ.normed volume) := (φ.contDiff_normed (n := ⊤)).continuous
  have existsAt : ConvolutionExistsAt (φ.normed volume) F p (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      bumpContinuous locallyIntegrable p
  have comparison (c : ℝ) : ConvolutionExistsAt (φ.normed volume) (fun _ => c) p (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      bumpContinuous (locallyIntegrable_const c) p
  have exactConstant (c : ℝ) : ((φ.normed volume) ⋆ (fun _ => c)) p = c :=
    φ.normed_convolution_eq_right (μ := volume) (fun _ _ => rfl)
  have lower := convolution_mono_right (comparison κ) existsAt φ.nonneg_normed (fun z => (band z).1)
  have upper := convolution_mono_right existsAt (comparison B) φ.nonneg_normed (fun z => (band z).2)
  rw [exactConstant κ] at lower
  rw [exactConstant B] at upper
  exact ⟨lower, upper⟩

private def timePartial (F : ℝ × ℝ → ℝ) (t y : ℝ) : ℝ :=
  fderiv ℝ F (t, y) (1, 0)

private theorem hasDerivAt_timePartial {F : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ F)
    (t y : ℝ) : HasDerivAt (fun s => F (s, y)) (timePartial F t y) t := by
  have pair : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t pair

/-- Measurable coefficients on the physical rectangle admit a globally
smooth sequence with the exact pointwise coefficient band. Its original
time derivative divided by the coefficient is bounded on that rectangle
for each sequence member. The sequence converges to the original
coefficient almost everywhere on the same physical rectangle. -/
theorem exists_smooth_approximation {h T κ B : ℝ} {K : ℝ → ℝ → ℝ}
    (positive : 0 < κ) (ordered : κ ≤ B)
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc κ B) :
    ∃ Kₙ Kt : ℕ → ℝ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (Function.uncurry (Kₙ n))) ∧
      (∀ n t y, Kₙ n t y ∈ Icc κ B) ∧
      (∀ n t y, HasDerivAt (fun s => Kₙ n s y) (Kt n t y) t) ∧
      (∀ n, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 h, Kt n t y / Kₙ n t y ≤ C) ∧
      (∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2))) := by
  obtain ⟨F, Fmeasurable, Fband, agrees⟩ := exists_bounded_extension ordered measurable band
  have locallyIntegrable : LocallyIntegrable F volume := by
    refine (memLp_top_of_bound Fmeasurable.aestronglyMeasurable B
      (Eventually.of_forall fun p => ?_)).locallyIntegrable le_top
    rw [Real.norm_eq_abs, abs_of_nonneg (positive.le.trans (Fband p).1)]
    exact (Fband p).2
  let G (n : ℕ) : ℝ × ℝ → ℝ := ((bump n).normed volume) ⋆ F
  have smooth (n : ℕ) : ContDiff ℝ ∞ (G n) :=
    (bump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bump n).contDiff_normed locallyIntegrable
  have range (n : ℕ) (p : ℝ × ℝ) : G n p ∈ Icc κ B :=
    convolution_band locallyIntegrable Fband (bump n) p
  refine ⟨fun n t y => G n (t, y), fun n => timePartial (G n), smooth,
    fun n t y => range n (t, y), fun n => hasDerivAt_timePartial (smooth n), ?_, ?_⟩
  · intro n
    have rate : Continuous (Function.uncurry (timePartial (G n))) :=
      ((smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    have ratio := rate.div (smooth n).continuous (fun p => (positive.trans_le (range n p).1).ne')
    obtain ⟨C, upper⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ratio.continuousOn
    refine ⟨C, fun t ht y hy => ?_⟩
    have bound : ‖timePartial (G n) t y / G n (t, y)‖ ≤ C := upper (t, y) ⟨ht, hy⟩
    rw [Real.norm_eq_abs] at bound
    exact (le_abs_self _).trans bound
  · have radii : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have relativeRadii : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn := by
      filter_upwards with n
      simp only [bump]
      linarith
    have limit := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      radii relativeRadii locallyIntegrable
    filter_upwards [ae_mono (Measure.restrict_le_self (μ := (volume : Measure (ℝ × ℝ)))) limit,
      agrees] with p converges same
    change F p = K p.1 p.2 at same
    rw [← same]
    exact converges

end
end Navier.Semantics.DriftNearUniformCoefficientApproximation

/-- info: 'Navier.Semantics.DriftNearUniformCoefficientApproximation.exists_smooth_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformCoefficientApproximation.exists_smooth_approximation
