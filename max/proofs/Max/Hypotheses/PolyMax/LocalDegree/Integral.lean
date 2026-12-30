import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Integrating derivatives in a compactly supported family -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {L : Set E}

private theorem null_directional {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (u : E) :
    Integrable (fun x => fderiv ℝ f x u) μ ∧ ∫ x, fderiv ℝ f x u ∂μ = 0 := by
  have cs : HasCompactSupport (fun x => fderiv ℝ f x u) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L u) rfl
  have cont : Continuous (fun x => fderiv ℝ f x u) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := cont.integrable_of_hasCompactSupport (μ := μ) cs
  refine ⟨h, ?_⟩
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ => (1 : ℝ)) (g := f) (v := u) (by simp)
    (by simpa using! h)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using eq

variable {f : ℝ × E → ℝ}

theorem space_deriv (smooth : ContDiff ℝ 1 f) (compact : IsCompact L)
    (outside : ∀ t x, x ∉ L → f (t,x) = 0) (t : ℝ) (v : E) :
    Integrable (fun x => fderiv ℝ f (t,x) (0,v)) μ ∧
    ∫ x, fderiv ℝ f (t,x) (0,v) ∂μ = 0 := by
  let g := fun x => f (t,x)
  have hg : ContDiff ℝ 1 g := smooth.comp (contDiff_const.prodMk contDiff_id)
  have cs : HasCompactSupport g := .of_support_subset_isCompact compact
    fun x hx => by_contra fun h => hx (outside t x h)
  have eq : (fun x => fderiv ℝ f (t,x) (0,v)) = (fun x => fderiv ℝ g x v) := by
    funext x
    have h := ((smooth.differentiable one_ne_zero (t,x)).hasFDerivAt).comp x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change _ = fderiv ℝ (f ∘ fun x => (t,x)) x v
    rw [h.fderiv]
    rfl
  rw [eq]
  exact null_directional μ hg cs v

omit [FiniteDimensional ℝ E] in
theorem time_deriv (smooth : ContDiff ℝ 1 f) (compact : IsCompact L)
    (outside : ∀ t x, x ∉ L → f (t,x) = 0) (t : ℝ) :
    Integrable (fun x => fderiv ℝ f (t,x) (1,0)) μ ∧
    HasDerivAt (fun u => ∫ x, f (u,x) ∂μ) (∫ x, fderiv ℝ f (t,x) (1,0) ∂μ) t := by
  let d := fun p => fderiv ℝ f p ((1,0) : ℝ × E)
  have hd : Continuous d :=
    (smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have diff (x : E) (u : ℝ) : HasDerivAt (fun s => f (s,x)) (d (u,x)) u :=
    (smooth.differentiable one_ne_zero (u,x)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x))
  have cs : HasCompactSupport (fun x => f (t,x)) := .of_support_subset_isCompact compact
    fun x hx => by_contra fun h => hx (outside t x h)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod compact
    ).exists_bound_of_continuousOn hd.continuousOn
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => f (u,x)) (F' := fun u x => d (u,x))
    (bound := L.indicator fun _ => C) (μ := μ)
    (s := Icc (t-1) (t+1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun u =>
      (smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((smooth.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport cs)
    ((hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x u hu => ?_)
    ((integrable_indicator_iff compact.measurableSet).mpr
      (integrableOn_const compact.measure_lt_top.ne))
    (Eventually.of_forall fun x u _ => diff x u)
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx]
    exact hC (u,x) ⟨hu,hx⟩
  · have vanish : d (u,x) = 0 := (diff x u).unique (by
      simp_rw [fun s => outside s x hx]
      exact hasDerivAt_const _ _)
    rw [vanish, norm_zero, indicator_of_notMem hx]

end
end Max.Hypotheses.PolyMax.LocalDegree
