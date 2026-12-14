import Navier.Semantics.FreeSurfaceGlobalStateSpace
import Navier.Semantics.FreeSurfaceModeTractionContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Nonnegative Tonelli statements, with a.e. finiteness preceding real series identities. -/

namespace Navier.Semantics.FreeSurfaceCountableEnergy

open Set Filter MeasureTheory
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Integrated nonnegative modal energies define an actual a.e. finite sum.
The real tsum is used as an integrand only after this finiteness is proved. -/
theorem nonnegative_series {ι T : Type*} [Countable ι] [MeasurableSpace T]
    (μ : Measure T) (f : ι → T → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (nonnegative : ∀ i t, 0 ≤ f i t)
    (summed : Summable (fun i => ∫ t, f i t ∂μ)) :
    (∀ᵐ t ∂μ, Summable (fun i => f i t)) ∧
      Integrable (fun t => ∑' i, f i t) μ ∧
      (∫ t, ∑' i, f i t ∂μ) = ∑' i, ∫ t, f i t ∂μ := by
  have measurable (i : ι) : AEMeasurable (fun t => ENNReal.ofReal (f i t)) μ :=
    (hf i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have integralIdentity (i : ι) :
      (∫⁻ t, ENNReal.ofReal (f i t) ∂μ) = ENNReal.ofReal (∫ t, f i t ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (nonnegative i))).symm
  have finite : (∫⁻ t, ∑' i, ENNReal.ofReal (f i t) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum measurable]
    simp_rw [integralIdentity]
    exact summed.tsum_ofReal_ne_top
  have aeFinite := ae_lt_top' (AEMeasurable.tsum measurable) finite
  have aeSummable : ∀ᵐ t ∂μ, Summable (fun i => f i t) := by
    filter_upwards [aeFinite] with t ht
    simpa only [ENNReal.toReal_ofReal (nonnegative _ _)] using ENNReal.summable_toReal ht.ne
  have aeIdentity : (fun t => (∑' i, ENNReal.ofReal (f i t)).toReal) =ᵐ[μ]
      fun t => ∑' i, f i t := by
    filter_upwards [aeSummable] with t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => nonnegative i t) ht,
      ENNReal.toReal_ofReal (tsum_nonneg (fun i => nonnegative i t))]
  have integrable := (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum measurable) finite).congr aeIdentity
  have normSummed : Summable (fun i => ∫ t, ‖f i t‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonnegative _ _)] using summed
  exact ⟨aeSummable, integrable,
    (integral_tsum_of_summable_integral_norm hf normSummed).symm⟩

theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

theorem nonnegative_interval_le {a b s t : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (timeMeasure a b)) (nonnegative : ∀ r, 0 ≤ f r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    (∫ r in s..t, f r) ≤ ∫ r, f r ∂timeMeasure a b := by
  rw [intervalIntegral.integral_of_le order]
  exact setIntegral_mono_set hf (ae_of_all _ nonnegative)
    (ae_of_all _ (fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩))

theorem interval_integral_nonnegative {a b : ℝ} {f : ℝ → ℝ}
    (order : a ≤ b) (nonnegative : ∀ r, 0 ≤ f r) : 0 ≤ ∫ r in a..b, f r :=
  intervalIntegral.integral_nonneg_of_forall order nonnegative

theorem time_integral_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ordered : a ≤ b) (f : ℝ → E) :
    (∫ r, f r ∂timeMeasure a b) = ∫ r in a..b, f r := by
  rw [timeMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ordered]

theorem nonnegative_subinterval_series {ι : Type*} [Countable ι]
    {a b s t : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) (timeMeasure a b)) (nonnegative : ∀ i r, 0 ≤ f i r)
    (summed : Summable (fun i => ∫ r in s..t, f i r))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    (∀ᵐ r ∂timeMeasure s t, Summable (fun i => f i r)) ∧
      IntervalIntegrable (fun r => ∑' i, f i r) volume s t ∧
      (∫ r in s..t, ∑' i, f i r) = ∑' i, ∫ r in s..t, f i r := by
  have localIntegrable (i : ι) : Integrable (f i) (timeMeasure s t) :=
    (hf i).mono_measure (Measure.restrict_mono_set volume (Icc_subset_Icc hs.1 ht.2))
  have sumTime : Summable (fun i => ∫ r, f i r ∂timeMeasure s t) := by
    simpa only [time_integral_eq_interval order] using summed
  obtain ⟨aeSum, integrable, identity⟩ := nonnegative_series (timeMeasure s t) f localIntegrable nonnegative sumTime
  refine ⟨aeSum, ?_, ?_⟩
  · exact intervalIntegrable_of_time integrable ⟨le_rfl, order⟩ ⟨order, le_rfl⟩
  · simpa only [time_integral_eq_interval order] using identity

end
end Navier.Semantics.FreeSurfaceCountableEnergy
