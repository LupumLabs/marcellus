import Navier.Semantics.DriftStepProfile
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Boundary traces of the existing laminar slab step profile. -/

namespace Navier.Semantics.DriftStepProfile

open Set Filter Real Finset Erfc ErfcShape DriftSlab FreeSurfaceModeFamily DriftPort
open scoped Topology

set_option autoImplicit false

private theorem slabShape_surface {R : ℝ} (aspect : 0 < R) : slabShape R 0 = 1 := by
  obtain ⟨lower, upper⟩ := slabShape_bracket aspect (le_refl 0)
  have base : shape 0 = 1 := by simp [shape, erfc_zero]
  have image : imageBracket R 0 0 = 0 := by simp [imageBracket]
  rw [base] at lower
  rw [base, image, add_zero] at upper
  exact le_antisymm upper lower

private theorem slabCurve_bed {R : ℝ} (aspect : 0 < R) : slabCurve R R = 0 := by
  have cancel (N : ℕ) : curveImage R R N = 0 := by
    unfold curveImage
    apply sum_eq_zero
    intro n _
    have same : (n : ℝ) * R + R / 2 = (n + 1) * R - R / 2 := by ring
    rw [same, sub_self, mul_zero]
  have limit := (slabCurve_tendstoUniformlyOn aspect).tendsto_at
    (show R ∈ Icc 0 R from ⟨aspect.le, le_rfl⟩)
  exact tendsto_nhds_unique limit (by simpa only [cancel] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

/-- The prescribed shear is exactly the surface value of the slab step. -/
theorem stepShear_surface (p : Point) (S : ℝ) {t : ℝ} (time : 0 < t) :
    stepShear p S t 1 = S := by
  have surface : clamp (1 : ℝ) = 1 := clamp_eq ⟨zero_le_one, le_rfl⟩
  simp only [stepShear, stepDepth, surface, sub_self, mul_zero,
    slabShape_surface (stepRatio_pos p time), mul_one]

/-- In physical depth, the speed of the unit kinematic-flux step has surface flux one. -/
theorem stepSpeed_unit_surface_flux (p : Point) {t : ℝ} (time : 0 < t) :
    HasDerivAt (fun y : ℝ => stepSpeed p (kinematic p)⁻¹ t (1 - y / p.1.depth))
      (-(kinematic p)⁻¹) 0 ∧ -kinematic p * (-(kinematic p)⁻¹) = 1 := by
  have positive : 0 < kinematic p := div_pos p.2.viscosity p.2.density
  constructor
  · have depthMap : HasDerivAt (fun y : ℝ => 1 - y / p.1.depth) (-(1 / p.1.depth)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).div_const p.1.depth).const_sub 1
    have top : (fun y : ℝ => 1 - y / p.1.depth) 0 = 1 := by simp
    have speed := hasDerivAt_stepSpeed p (kinematic p)⁻¹ t 1
    rw [stepShear_surface p _ time] at speed
    rw [← top] at speed
    refine (speed.comp 0 depthMap).congr_deriv ?_
    field_simp [p.2.depth.ne']
  · rw [neg_mul_neg, mul_inv_cancel₀ positive.ne']

private theorem stepCurve_bed (p : Point) (S : ℝ) {t : ℝ} (time : 0 < t) :
    stepCurve p S t 0 = 0 := by
  have bed : clamp (0 : ℝ) = 0 := clamp_eq ⟨le_rfl, zero_le_one⟩
  simp only [stepCurve, stepDepth, bed, sub_zero, mul_one,
    slabCurve_bed (stepRatio_pos p time), mul_zero]

/-- Reflection at the bed gives a zero derivative of the shear from inside the slab. -/
theorem hasDerivWithinAt_stepShear_bed (p : Point) (S : ℝ) {t : ℝ} (time : 0 < t) :
    HasDerivWithinAt (stepShear p S t) 0 (Ici 0) 0 := by
  have interior : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (stepShear p S t) (p.1.depth * stepCurve p S t s) s :=
    fun _ inside => hasDerivAt_stepShear p S time inside
  have nearby : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (interior s hs).differentiableAt.differentiableWithinAt)
    (continuous_stepShear p S t).continuousAt.continuousWithinAt nearby ?_
  have limit : Tendsto (fun s : ℝ => p.1.depth * stepCurve p S t s) (𝓝[>] 0) (𝓝 0) := by
    have atBed : ContinuousAt (fun s : ℝ => p.1.depth * stepCurve p S t s) 0 :=
      ((continuous_stepCurve p S t).const_mul p.1.depth).continuousAt
    have h : ContinuousWithinAt (fun s : ℝ => p.1.depth * stepCurve p S t s) (Ioi 0) 0 :=
      atBed.continuousWithinAt
    simpa only [ContinuousWithinAt, stepCurve_bed p S time, mul_zero] using h
  exact limit.congr' (by filter_upwards [nearby] with s hs using (interior s hs).deriv.symm)

end Navier.Semantics.DriftStepProfile

/-- info: 'Navier.Semantics.DriftStepProfile.stepShear_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepShear_surface

/-- info: 'Navier.Semantics.DriftStepProfile.stepSpeed_unit_surface_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepSpeed_unit_surface_flux

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivWithinAt_stepShear_bed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivWithinAt_stepShear_bed
