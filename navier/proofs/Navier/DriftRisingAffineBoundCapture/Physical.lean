import Navier.DriftRisingAffineBoundCapture.Meaning
import Navier.Semantics.DriftAffineKernelBound

/-! A checked affine moment for the same constant-viscosity rising image profile. -/

open Aeneas Aeneas.Std Result

namespace Navier.DriftRisingMomentPilot

open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.DriftBaseWindowPilot (durationValue densityValue stressValue momentValue)
open Navier.Semantics
open Navier.Semantics.FreeSurfaceModeFamily (Point)
open Navier.Semantics.DriftAffineSpectralCertificate (intercept)

set_option autoImplicit false

/-- The actual captured successful affine evaluator bounds the physical ramp
moment at every time in the original window, with the same medium. -/
theorem nativeMoment_le_of_evaluate_rising_affine_bound (p : Point)
    (ramp : RisingRampWords) (surviving : SurvivingUpperWords) (moment : MomentUpperWords)
    (out : affine_bound.AffineBoundAssessment)
    (actual : affine_bound.evaluate_rising_affine_bound ramp surviving moment = ok (.Ok out))
    (depth : p.1.depth = (depthValue out.ramp : ℝ))
    (density : p.1.density = (densityValue out.ramp.stress_window : ℝ))
    (viscosity : p.1.viscosity = (viscosityValue out.ramp : ℝ)) :
    let T := (durationValue out.ramp.stress_window : ℝ)
    let last := (stressValue out.ramp.stress_window 1 : ℝ)
    let a := last / (T * p.1.density)
    ∀ t ∈ Set.Icc 0 T,
      DriftShearNative.nativeMoment p.1.depth
        (fun s => DriftRisingRamp.speed p a t (p.1.depth * (1 - s))) ≤ (momentValue out.moment : ℝ) := by
  obtain ⟨rfl, data⟩ := evaluate_rising_affine_bound_successful ramp surviving moment out actual
  dsimp only
  refine DriftAffineKernelBound.nativeMoment_le_of_ramp_words p
    (Ihi := (survivingValue surviving : ℝ))
    (by exact_mod_cast data.duration_pos) (by exact_mod_cast data.last_nonneg) ?_ ?_
  · rw [depth, viscosity]
    exact_mod_cast data.surviving_le
  · have rational :
        (intercept * injectedValue ramp +
          DriftAffineSpectralCertificate.slope * survivingValue surviving) ^ 2 ≤ momentValue moment := by
      calc
        _ = (115817705300 * injectedValue ramp + 462522886962 * survivingValue surviving) ^ 2 /
            (10 : ℚ) ^ 24 := by
          unfold intercept DriftAffineSpectralCertificate.slope
          ring
        _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 24)).2
          (by simpa only [mul_comm (momentValue moment)] using data.moment_le)
    rw [density]
    rw [injectedValue] at rational
    exact_mod_cast rational

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.nativeMoment_le_of_evaluate_rising_affine_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.nativeMoment_le_of_evaluate_rising_affine_bound
