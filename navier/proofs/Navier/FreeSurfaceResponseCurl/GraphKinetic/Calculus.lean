import Navier.FreeSurfaceResponseCurl.GraphFlux.Geometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Leibniz differentiation of Cartesian columns and their horizontal mean. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization MeasureTheory Filter Set
open scoped ContDiff Interval Topology

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem fixedInterval_hasDerivAt {f ft : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (continuousF : Continuous (Function.uncurry f))
    (continuousFt : Continuous (Function.uncurry ft))
    (derivative : ∀ t z, HasDerivAt (fun s => f s z) (ft t z) t) :
    HasDerivAt (fun t => ∫ z in a..b, f t z) (∫ z in a..b, ft t₀ z) t₀ := by
  have cf (t : ℝ) : Continuous (f t) := continuousF.comp (by fun_prop : Continuous (fun z : ℝ => (t, z)))
  have cft (t : ℝ) : Continuous (ft t) := continuousFt.comp (by fun_prop : Continuous (fun z : ℝ => (t, z)))
  let s := Icc (t₀ - 1) (t₀ + 1)
  have near : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have compact : IsCompact (s ×ˢ [[a, b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, bound⟩ := compact.exists_bound_of_continuousOn continuousFt.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f) (F' := ft) (bound := fun _ => C) near
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf t₀).intervalIntegrable _ _) (cft t₀).aestronglyMeasurable
    (Eventually.of_forall fun z hz t ht => bound ⟨t, z⟩ ⟨ht, uIoc_subset_uIcc hz⟩)
    intervalIntegrable_const (Eventually.of_forall fun z _ t _ => derivative t z)).2

private theorem mul_hasDerivAt_of_left_zero {f g : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (zero : f t₀ = 0) (hg : ContinuousAt g t₀) :
    HasDerivAt (fun t => f t * g t) (d * g t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have slopes (t : ℝ) : slope (fun s => f s * g s) t₀ t = slope f t₀ t * g t := by
    rw [slope_def_module, slope_def_module, zero]
    simp only [smul_eq_mul, zero_mul, sub_zero, mul_assoc]
  rw [show slope (fun s => f s * g s) t₀ = (fun t => slope f t₀ t * g t) from funext slopes]
  exact hf.mul (hg.mono_left nhdsWithin_le_nhds)

/-- The moving top contributes the value of the integrand times the top's
physical rate, with the lower limit fixed. -/
theorem movingInterval_hasDerivAt {f ft : ℝ → ℝ → ℝ} {top : ℝ → ℝ} {a t₀ topRate : ℝ}
    (continuousF : Continuous (Function.uncurry f))
    (continuousFt : Continuous (Function.uncurry ft))
    (derivative : ∀ t z, HasDerivAt (fun s => f s z) (ft t z) t)
    (continuousTop : Continuous top) (topDerivative : HasDerivAt top topRate t₀) :
    HasDerivAt (fun t => ∫ z in a..top t, f t z)
      ((∫ z in a..top t₀, ft t₀ z) + f t₀ (top t₀) * topRate) t₀ := by
  let g (t : ℝ) := ∫ r in (0 : ℝ)..1, f t ((top t - top t₀) * r + top t₀)
  have cg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact continuousF.comp (by fun_prop : Continuous (fun q : ℝ × ℝ =>
      (q.1, (top q.1 - top t₀) * q.2 + top t₀)))
  have atTime : g t₀ = f t₀ (top t₀) := by
    simp [g, intervalIntegral.integral_const]
  have correct := mul_hasDerivAt_of_left_zero (topDerivative.sub_const (top t₀))
    (sub_self (top t₀)) cg.continuousAt
  rw [atTime, mul_comm topRate] at correct
  have h := (fixedInterval_hasDerivAt (a := a) (b := top t₀) continuousF continuousFt derivative).add correct
  change HasDerivAt (fun t => (∫ z in a..top t₀, f t z) + (top t - top t₀) * g t) _ _ at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change (∫ z in a..top t, f t z) = (∫ z in a..top t₀, f t z) + (top t - top t₀) * g t
  have cf : Continuous (f t) := continuousF.comp (by fun_prop : Continuous (fun z : ℝ => (t, z)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable a (top t₀)) (cf.intervalIntegrable (top t₀) (top t))]
  congr 1
  symm
  change (top t - top t₀) • (∫ r in (0 : ℝ)..1, f t ((top t - top t₀) * r + top t₀)) = _
  rw [intervalIntegral.smul_integral_comp_mul_add]
  simp

/-- Differentiation through the normalized mean on the fixed horizontal patch. -/
theorem normalizedMean_hasDerivAt (p : Parameters) {f ft : ℝ → Horizontal → ℝ} (t₀ : ℝ)
    (continuousF : Continuous (Function.uncurry f))
    (continuousFt : Continuous (Function.uncurry ft))
    (derivative : ∀ t x, HasDerivAt (fun s => f s x) (ft t x) t) :
    HasDerivAt (fun t => normalizedMean p (f t)) (normalizedMean p (ft t₀)) t₀ := by
  let inner (g : ℝ → Horizontal → ℝ) (t u : ℝ) :=
    period⁻¹ * ∫ v in (0 : ℝ)..period, g t (p.fundamental⁻¹ • (![u, v] : Horizontal))
  have continuousInner (g : ℝ → Horizontal → ℝ) (cg : Continuous g.uncurry) :
      Continuous (inner g).uncurry := by
    change Continuous (fun q : ℝ × ℝ => period⁻¹ *
      ∫ v in (0 : ℝ)..period, g q.1 (p.fundamental⁻¹ • (![q.2, v] : Horizontal)))
    apply Continuous.const_mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cg.comp (by change Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (q.1.1, p.fundamental⁻¹ • (![q.1.2, q.2] : Horizontal))); fun_prop)
  have innerDerivative (t u : ℝ) : HasDerivAt (fun s => inner f s u) (inner ft t u) t := by
    have c (g : ℝ → Horizontal → ℝ) (cg : Continuous g.uncurry) :
        Continuous (fun q : ℝ × ℝ => g q.1 (p.fundamental⁻¹ • (![u, q.2] : Horizontal))) :=
      cg.comp (by fun_prop : Continuous (fun q : ℝ × ℝ =>
        (q.1, p.fundamental⁻¹ • (![u, q.2] : Horizontal))))
    exact (fixedInterval_hasDerivAt (a := 0) (b := period)
      (f := fun s v => f s (p.fundamental⁻¹ • (![u, v] : Horizontal)))
      (ft := fun s v => ft s (p.fundamental⁻¹ • (![u, v] : Horizontal)))
      (c f continuousF) (c ft continuousFt) (fun s v => derivative s _)).const_mul _
  exact (fixedInterval_hasDerivAt (a := 0) (b := period)
    (continuousInner f continuousF) (continuousInner ft continuousFt) innerDerivative).const_mul _

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
