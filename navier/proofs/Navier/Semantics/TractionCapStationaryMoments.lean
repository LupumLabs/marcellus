import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Centered normalized projected area for the fixed stationary cosine family.

Coordinates range over `(-π,π]²`. Each axis is physical Lebesgue measure divided
by `2π`; their product is the probability area used by every integral below.
Coordinate points use the existing finite-function convention. Boundary slopes
and Cartesian loads remain Euclidean vectors in `TractionCapBoundary`.
-/

namespace Navier.Semantics.TractionCapStationaryMoments

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Point := Fin 2 → ℝ

def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

def axisMeasure : Measure ℝ :=
  (ENNReal.ofReal period)⁻¹ • volume.restrict (Ioc (-Real.pi) Real.pi)

instance axisMeasure_probability : IsProbabilityMeasure axisMeasure where
  measure_univ := by
    simp only [axisMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_neg_eq_add, smul_eq_mul]
    rw [show Real.pi + Real.pi = period by unfold period; ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr period_pos)
      ENNReal.ofReal_ne_top

def area : Measure Point := Measure.pi (fun _ : Fin 2 => axisMeasure)

instance area_probability : IsProbabilityMeasure area := by unfold area; infer_instance

def patch : Set Point := Icc (fun _ => -Real.pi) (fun _ => Real.pi)

theorem axisMeasure_ae_patch : ∀ᵐ u ∂axisMeasure, u ∈ Icc (-Real.pi) Real.pi := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact ⟨hu.1.le, hu.2⟩

theorem area_ae_patch : ∀ᵐ x ∂area, x ∈ patch := by
  have each (i : Fin 2) : ∀ᵐ x ∂area, x i ∈ Icc (-Real.pi) Real.pi :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 => axisMeasure) (i := i)).eventually
      axisMeasure_ae_patch
  filter_upwards [ae_all_iff.mpr each] with x hx
  exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Continuous f) : Integrable f area := by
  have h := hf.integrableOn_Icc (μ := area) (a := fun _ => -Real.pi)
    (b := fun _ => Real.pi)
  change Integrable f (area.restrict patch) at h
  rwa [Measure.restrict_eq_self_of_ae_mem area_ae_patch] at h

theorem continuous_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Continuous f) : MemLp f 2 area := by
  obtain ⟨C, bound⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [area_ae_patch] with x hx
  exact bound _ (mem_image_of_mem f hx)

theorem integral_axis (f : ℝ → ℝ) :
    (∫ u, f u ∂axisMeasure) = period⁻¹ * ∫ u in (-Real.pi)..Real.pi, f u := by
  simp only [axisMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal period_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

theorem integral_coordinate {f : ℝ → ℝ} (hf : Continuous f) (i : Fin 2) :
    (∫ x, f (x i) ∂area) = period⁻¹ * ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [area, integral_comp_eval hf.aestronglyMeasurable, integral_axis]

/-- The centered two-dimensional area is normalized in each physical axis.
This fixes the measure independently of any candidate or unknown graph. -/
theorem integral_area {f : Point → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂area) = period⁻¹ *
      ∫ u in (-Real.pi)..Real.pi,
        period⁻¹ * ∫ v in (-Real.pi)..Real.pi, f ![u, v] := by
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
      exact congrArg (fun h : Point → ℝ => ∫ x, h x ∂area) comp.symm
    _ = ∫ z, g z ∂(axisMeasure.prod axisMeasure) := preserving.integral_comp' g
    _ = ∫ u, ∫ v, f ![u, v] ∂axisMeasure ∂axisMeasure := integral_prod g integrableG
    _ = _ := by simp only [integral_axis]

private theorem integral_sin_four :
    (∫ u in (-Real.pi)..Real.pi, Real.sin u ^ 4) = 3 * Real.pi / 4 := by
  change (∫ u in (-Real.pi)..Real.pi, Real.sin u ^ (2 + 2)) = _
  rw [integral_sin_pow]
  norm_num [integral_sin_sq]
  ring

private theorem integral_sin_six :
    (∫ u in (-Real.pi)..Real.pi, Real.sin u ^ 6) = 5 * Real.pi / 8 := by
  change (∫ u in (-Real.pi)..Real.pi, Real.sin u ^ (4 + 2)) = _
  rw [integral_sin_pow]
  norm_num [integral_sin_four]
  ring

theorem cosine_mean_zero : (∫ x, Real.cos (x 0) ∂area) = 0 := by
  rw [integral_coordinate Real.continuous_cos]
  simp

theorem cosine_square_mean : (∫ x, Real.cos (x 0) ^ 2 ∂area) = 1 / 2 := by
  rw [integral_coordinate (Real.continuous_cos.pow 2)]
  simp only [integral_cos_sq, Real.cos_neg, Real.sin_neg, Real.sin_pi, mul_zero,
    sub_neg_eq_add, period]
  field_simp
  ring

theorem cosine_square_sine_square_mean :
    (∫ x, Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 2 ∂area) = 1 / 8 := by
  rw [integral_coordinate (f := fun u => Real.cos u ^ 2 * Real.sin u ^ 2) (by fun_prop) 0]
  have identity : (fun u : ℝ => Real.cos u ^ 2 * Real.sin u ^ 2) =
      (fun u => Real.sin u ^ 2 - Real.sin u ^ 4) := by
    funext u
    have h : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [h]
    ring
  rw [identity, intervalIntegral.integral_sub
    ((Real.continuous_sin.pow 2).intervalIntegrable (-Real.pi) Real.pi)
    ((Real.continuous_sin.pow 4).intervalIntegrable (-Real.pi) Real.pi),
    integral_sin_sq, integral_sin_four]
  simp [period]
  field_simp
  ring

theorem cosine_square_sine_fourth_mean :
    (∫ x, Real.cos (x 0) ^ 2 * Real.sin (x 0) ^ 4 ∂area) = 1 / 16 := by
  rw [integral_coordinate (f := fun u => Real.cos u ^ 2 * Real.sin u ^ 4) (by fun_prop) 0]
  have identity : (fun u : ℝ => Real.cos u ^ 2 * Real.sin u ^ 4) =
      (fun u => Real.sin u ^ 4 - Real.sin u ^ 6) := by
    funext u
    have h : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [h]
    ring
  rw [identity, intervalIntegral.integral_sub
    ((Real.continuous_sin.pow 4).intervalIntegrable (-Real.pi) Real.pi)
    ((Real.continuous_sin.pow 6).intervalIntegrable (-Real.pi) Real.pi),
    integral_sin_four, integral_sin_six]
  unfold period
  field_simp
  ring

end

end Navier.Semantics.TractionCapStationaryMoments

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.Point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.Point

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.period

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.period_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.period_pos

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure_probability

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area_probability

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.axisMeasure_ae_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.axisMeasure_ae_patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.area_ae_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.area_ae_patch

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.continuous_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.continuous_integrable

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.continuous_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.continuous_memLp

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_axis

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_coordinate

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.integral_area

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_mean_zero

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_square_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_square_mean

/-- info: 'Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_fourth_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryMoments.cosine_square_sine_fourth_mean
