import Navier.Semantics.TractionCapStationaryFamilies

/-! Phase, direction, pressure and whole-tube regressions for the four families. -/

namespace Navier.Semantics.TractionCapStationaryFamiliesRegressions

open Set MeasureTheory TractionCapBoundary TractionCapStationaryMoments
open TractionCapStationaryFamilyMoments TractionCapStationaryFamilies
open TractionCapStationary (maxSlope)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem mixed_phase_absolute_cross_positive :
    0 < ∫ x, |Real.cos (x 0) * phaseCosine x| ∂area := by
  rw [mixed_absolute_moment]
  positivity

theorem pure_shear_is_transverse (x : Point) :
    load .transverseShear x 0 = 0 ∧
      load .transverseShear x 1 = shearAmplitude * phaseCosine x ∧
        load .transverseShear x 2 = 0 := by simp [load]

theorem mixed_shear_is_longitudinal (x : Point) :
    load .mixedSigned x 0 = shearAmplitude * phaseCosine x ∧
      load .mixedSigned x 1 = 0 ∧ load .mixedSigned x 2 = Real.cos (x 0) := by simp [load]

theorem flat_shear_uses_common_positive_tube (x : Point) :
    candidate .transverseShear x = 0 ∧ restoring .transverseShear x = 0 ∧ 0 < maxSlope :=
  ⟨rfl, rfl, TractionCapStationary.maxSlope_pos⟩

theorem cosine_families_keep_nonlinear_restoring (x : Point) :
    restoring .mixedSigned x = TractionCapStationary.restoring x ∧
      restoring .upwardNormal x = TractionCapStationary.restoring x ∧
        restoring .upwardMixed x = TractionCapStationary.restoring x := ⟨rfl, rfl, rfl⟩

theorem upward_pressure_keeps_effective_stress (x : Point) :
    pressure .upwardNormal x = -1 ∧ pressure .upwardMixed x = -1 ∧
      restoring .upwardNormal x - pressure .upwardNormal x = TractionCapStationary.restoring x + 1 ∧
        restoring .upwardMixed x - pressure .upwardMixed x = TractionCapStationary.restoring x + 1 := by
  simp [pressure, restoring]

theorem upward_load_nonnegative (x : Point) :
    0 ≤ load .upwardNormal x 2 ∧ load .upwardNormal x 2 ≤ 2 ∧
      0 ≤ load .upwardMixed x 2 ∧ load .upwardMixed x 2 ≤ 2 := by
  have h := abs_le.mp (Real.abs_cos_le_one (x 0))
  change 0 ≤ 1 + Real.cos (x 0) ∧ 1 + Real.cos (x 0) ≤ 2 ∧
    0 ≤ 1 + Real.cos (x 0) ∧ 1 + Real.cos (x 0) ≤ 2
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.2]
  constructor <;> linarith [h.1, h.2]

theorem upward_load_peak_two : load .upwardNormal (0 : Point) 2 = 2 ∧
    load .upwardMixed (0 : Point) 2 = 2 := by
  change (1 + Real.cos ((0 : Point) 0) = 2) ∧ (1 + Real.cos ((0 : Point) 0) = 2)
  norm_num

theorem fixed_phase_is_nonzero : phase = Real.pi / 4 ∧ phase ≠ 0 := by
  constructor
  · rfl
  · unfold phase
    positivity

theorem upward_load_trough_zero :
    load .upwardNormal (![Real.pi, 0] : Point) 2 = 0 ∧
      load .upwardMixed (![Real.pi, 0] : Point) 2 = 0 := by
  change (1 + Real.cos Real.pi = 0) ∧ (1 + Real.cos Real.pi = 0)
  norm_num

theorem mixed_signed_load_trough_negative :
    load .mixedSigned (![Real.pi, 0] : Point) 2 = -1 := by
  change Real.cos Real.pi = -1
  exact Real.cos_pi

theorem flat_shear_zero_slope_defect_positive :
    0 < ‖boundary
      (restoring .transverseShear (![-phase, 0] : Point) -
        pressure .transverseShear (![-phase, 0] : Point))
      (load .transverseShear (![-phase, 0] : Point)) (0 : Horizontal)‖ ^ 2 := by
  rw [boundary_norm_sq]
  norm_num [restoring, pressure, load, phaseCosine, jacobian, radiusJacobian, horizontal,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, shearAmplitude]
  positivity

theorem sampled_height_cannot_change_family_boundary (family : Family) (x : Point)
    (slope : Horizontal) (height₁ height₂ : ℝ) :
    stationaryBoundary (restoring family x) (pressure family x) (load family x) height₁ slope =
      stationaryBoundary (restoring family x) (pressure family x) (load family x) height₂ slope := rfl

theorem upward_candidate_cancellation_retains_positive_cross :
    (∫ x, TractionCapStationary.restoring x * |phaseCosine x| ∂area) = 0 ∧
      0 < ∫ x, |TractionCapStationary.restoring x + 1| * |phaseCosine x| ∂area := by
  refine ⟨restoring_abs_phase_mean_zero, ?_⟩
  rw [upward_absolute_moment]
  positivity

theorem upward_complete_cap_strictly_exceeds_signed :
    (∫ x, capSquared maxSlope (TractionCapStationary.restoring x) (TractionCapStationary.load x) ∂area) <
      ∫ x, capSquared maxSlope (restoring .upwardNormal x - pressure .upwardNormal x)
        (load .upwardNormal x) ∂area := by
  rw [upward_normal_cap_integral]
  nlinarith [sq_pos_of_pos TractionCapStationary.maxSlope_pos,
    sq_nonneg (radiusJacobian maxSlope - 1)]

theorem original_four_cap_constants :
    defectCap .transverseShear = 708 / 10 ^ 6 ∧ defectCap .mixedSigned = 829 / 10 ^ 6 ∧
      defectCap .upwardNormal = 251 / 10 ^ 6 ∧ defectCap .upwardMixed = 909 / 10 ^ 6 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem two_component_trial_slope_admitted :
    ‖(WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ≤ maxSlope := by
  apply (sq_le_sq₀ (norm_nonneg _) TractionCapStationary.maxSlope_pos.le).mp
  have square : ‖(WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ^ 2 = maxSlope ^ 2 / 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [square]
  nlinarith [sq_nonneg maxSlope]

theorem every_family_covers_both_slope_components (family : Family) (x : Point) :
    ‖boundary (restoring family x - pressure family x) (load family x)
      (WithLp.toLp 2 ![maxSlope / 2, maxSlope / 2] : Horizontal)‖ ^ 2 ≤
      capSquared maxSlope (restoring family x - pressure family x) (load family x) :=
  boundary_norm_sq_le_cap TractionCapStationary.maxSlope_pos.le _ _ _ two_component_trial_slope_admitted

end

end Navier.Semantics.TractionCapStationaryFamiliesRegressions

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_phase_absolute_cross_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_phase_absolute_cross_positive

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.pure_shear_is_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.pure_shear_is_transverse

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_shear_is_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_shear_is_longitudinal

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_uses_common_positive_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_uses_common_positive_tube

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.cosine_families_keep_nonlinear_restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.cosine_families_keep_nonlinear_restoring

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_pressure_keeps_effective_stress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_pressure_keeps_effective_stress

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_nonnegative

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_peak_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_peak_two

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.fixed_phase_is_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.fixed_phase_is_nonzero

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_trough_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_load_trough_zero

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_signed_load_trough_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.mixed_signed_load_trough_negative

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_zero_slope_defect_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.flat_shear_zero_slope_defect_positive

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.sampled_height_cannot_change_family_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.sampled_height_cannot_change_family_boundary

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_candidate_cancellation_retains_positive_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_candidate_cancellation_retains_positive_cross

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_complete_cap_strictly_exceeds_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.upward_complete_cap_strictly_exceeds_signed

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.original_four_cap_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.original_four_cap_constants

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.two_component_trial_slope_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.two_component_trial_slope_admitted

/-- info: 'Navier.Semantics.TractionCapStationaryFamiliesRegressions.every_family_covers_both_slope_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFamiliesRegressions.every_family_covers_both_slope_components
