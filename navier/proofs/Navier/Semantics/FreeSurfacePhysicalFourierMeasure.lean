import Navier.Semantics.FreeSurfaceGlobalStateSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Normalized physical area and the existing real patch mean. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourier

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def axisMeasure : Measure ℝ :=
  (ENNReal.ofReal period)⁻¹ • volume.restrict (Ioc 0 period)

instance : IsProbabilityMeasure axisMeasure where
  measure_univ := by
    simp only [axisMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr period_pos) ENNReal.ofReal_ne_top

/-- Probability area on one physical 2π by 2π period. -/
def area : Measure Horizontal := Measure.pi (fun _ : Fin 2 => axisMeasure)

instance : IsProbabilityMeasure area := by unfold area; infer_instance

def patch : Set Horizontal := Icc 0 (fun _ => period)

theorem axisMeasure_ae_patch : ∀ᵐ u ∂axisMeasure, u ∈ Icc 0 period := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact ⟨hu.1.le, hu.2⟩

theorem area_ae_patch : ∀ᵐ x ∂area, x ∈ patch := by
  have each (i : Fin 2) : ∀ᵐ x ∂area, x i ∈ Icc 0 period :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 => axisMeasure) (i := i)).eventually
      axisMeasure_ae_patch
  filter_upwards [ae_all_iff.mpr each] with x hx
  exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Horizontal → E} (hf : Continuous f) : Integrable f area := by
  have h := hf.integrableOn_Icc (μ := area) (a := (0 : Horizontal))
    (b := fun _ => period)
  change Integrable f (area.restrict patch) at h
  rwa [Measure.restrict_eq_self_of_ae_mem area_ae_patch] at h

theorem continuous_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Horizontal → E} (hf : Continuous f) : MemLp f 2 area := by
  obtain ⟨C, bound⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [area_ae_patch] with x hx
  exact bound _ (mem_image_of_mem f hx)

theorem integral_axis (f : ℝ → ℝ) :
    (∫ u, f u ∂axisMeasure) = period⁻¹ * ∫ u in (0 : ℝ)..period, f u := by
  simp only [axisMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le period_pos.le]

theorem area_patchMean {f : Horizontal → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂area) = patchMean f := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let g : ℝ × ℝ → ℝ := fun z => f ![z.1, z.2]
  have preserving : MeasurePreserving e area (axisMeasure.prod axisMeasure) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => axisMeasure)
  have comp : g ∘ e = f := by
    funext x
    have eta : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    simp only [Function.comp_apply, g, e, MeasurableEquiv.piFinTwo_apply, eta]
  have integrableG : Integrable g (axisMeasure.prod axisMeasure) := by
    apply (preserving.integrable_comp_emb e.measurableEmbedding).mp
    simpa only [comp] using continuous_integrable hf
  calc
    (∫ x, f x ∂area) = ∫ x, g (e x) ∂area := by
      exact congrArg (fun h : Horizontal → ℝ => ∫ x, h x ∂area) comp.symm
    _ = ∫ z, g z ∂(axisMeasure.prod axisMeasure) := preserving.integral_comp' g
    _ = ∫ u, ∫ v, f ![u, v] ∂axisMeasure ∂axisMeasure := integral_prod g integrableG
    _ = patchMean f := by simp only [integral_axis, patchMean]

abbrev HeightL2 := Lp ℝ 2 area
abbrev SlopeVector := EuclideanSpace ℝ (Fin 2)
abbrev SlopeL2 := Lp SlopeVector 2 area

def toL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Horizontal → E) (hf : Continuous f) : Lp E 2 area :=
  (continuous_memLp hf).toLp f

theorem toL2_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Horizontal → E) (hf : Continuous f) : toL2 f hf =ᵐ[area] f :=
  MemLp.coeFn_toLp _

theorem toL2_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Horizontal → E) (hf : Continuous f) (hg : Continuous g) :
    toL2 (f + g) (hf.add hg) = toL2 f hf + toL2 g hg := rfl

theorem toL2_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : Horizontal → E) (hf : Continuous f) :
    toL2 (c • f) (hf.const_smul c) = c • toL2 f hf := rfl

theorem toL2_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : Horizontal → E) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (toL2 f hf) (toL2 g hg) = patchMean (fun x => inner ℝ (f x) (g x)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℝ (f x) (g x) ∂area := by
      apply integral_congr_ae
      filter_upwards [toL2_ae f hf, toL2_ae g hg] with x hx hy
      rw [hx, hy]
    _ = _ := area_patchMean (hf.inner hg)

theorem toL2_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Horizontal → E) (hf : Continuous f) :
    ‖toL2 f hf‖ ^ 2 = patchMean (fun x => ‖f x‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, toL2_inner]
  simp only [real_inner_self_eq_norm_sq]

end
end Navier.Semantics.FreeSurfacePhysicalFourier
