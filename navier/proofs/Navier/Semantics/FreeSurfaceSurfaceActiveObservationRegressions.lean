import Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope

/-! Signed phase and original-mass controls for the two-mode adapter. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeKineticRegressions
open FreeSurfaceFiniteFootprint
open FreeSurfaceSurfaceActiveObservationSpatial FreeSurfaceSurfaceActiveObservationShutter
open FreeSurfaceSurfaceActiveObservationEnvelope
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem same_centered_detector :
    moment detector unitX.wavevector = row ∧ moment detector doubleY.wavevector = row := by
  exact ⟨detector_moment 0, detector_moment 1⟩

theorem sine_phases_are_null (u v : ℝ) :
    observation ![WithLp.toLp 2 ![0, u], WithLp.toLp 2 ![0, v]] = 0 := by
  simp [observation_formula]

theorem opposite_raw_cosines_cancel (c : ℝ) :
    observation ![rawPhase c, rawPhase (-c)] = 0 := by
  rw [observation_formula]
  change gain * (c / Real.sqrt 2 + (-c) / Real.sqrt 2) = 0
  ring

theorem both_raw_cosines_reinforce {H J : ℝ} (positiveH : 0 < H) (positiveJ : 0 < J) :
    0 < detector.mean (fun x => H * Real.cos (x 0) + J * Real.cos (2 * x 1)) := by
  rw [raw_observation]
  positivity

theorem pure_sine_shutter_null {a b : ℝ} (ordered : a ≤ b) (u v : ℝ → ℝ) :
    boxExposure a b (fun t => ![WithLp.toLp 2 ![0, u t], WithLp.toLp 2 ![0, v t]]) = 0 := by
  rw [box_exposure_eq ordered]
  simp_rw [sine_phases_are_null]
  simp

theorem half_coverage_keeps_original_mass :
    coveredBoxExposure 0 2 0 1 (fun _ => ![WithLp.toLp 2 ![1, 0], 0]) = gain / 2 := by
  rw [covered_constant (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1),
    observation_formula]
  simp
  ring

theorem full_constant_box {a b : ℝ} (positive : a < b) (z : Fin 2 → PhaseVector) :
    boxExposure a b (fun _ => z) = observation z := by
  change coveredBoxExposure a b a b (fun _ => z) = _
  rw [covered_constant positive.le positive.le, div_self (sub_pos.mpr positive).ne', one_mul]

theorem initial_mismatches_remain (H0 cH E0 delta duration : ℝ) :
    average H0 cH E0 delta 0 0 duration =
      H0 + cH * (E0 * duration / 2 + delta * duration ^ 2 / 6) := by
  simp [FreeSurfaceSurfaceActiveObservationEnvelope.average]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions
