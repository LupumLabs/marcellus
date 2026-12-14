import Navier.DriftRisingAffineBoundCapture.PortFamily
import Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort

/-! The successful emitted affine assessment supplies the same occupied unit port. -/

namespace Navier.DriftRisingMomentPilot.UnitPort

open Aeneas Aeneas.Std Result Set MeasureTheory
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.DriftBaseWindowPilot (durationValue densityValue stressValue momentValue)
open Navier.Semantics.DriftLoad (DriftCoefficients)
open Navier.Semantics.DriftRisingRamp (normalizedSpeed)
open Navier.Semantics.DriftRisingRampUnitCell (coefficients slope)
open Navier.Semantics.DriftSharpMeaning (SharpCell)
open Navier.FreeSurface.PiecewiseCharge
open DriftPortFamily (PortFamily)
open DriftRisingUnitPort (medium stop words cell exponent growth mode_rows history_rows physical_premise)
open PhysicalModeAdapter (scaledPoint)
open DriftAllowanceRows (modelCoefficients)

set_option autoImplicit false
set_option exponentiation.threshold 8192

noncomputable section

/-- Original binary64 operands of the native unit fixture. -/
def ramp : RisingRampWords :=
  ⟨⟨0x4001c00000000000#u64, 0x3ff0000000000000#u64,
      Array.make 2#usize [0#u64, 0x3ff0000000000000#u64]⟩,
    0x3ff0000000000000#u64, 0x3ff0000000000000#u64⟩

def surviving : SurvivingUpperWords := ⟨0x8000000000000000#u64, (-63)#i32⟩

def moment : MomentUpperWords := ⟨0xb800000000000000#u64, (-65)#i32⟩

/-- The exact original words used by the same physical and row fixture. -/
theorem word_values :
    durationValue ramp.stress_window = 71 / 32 ∧
    densityValue ramp.stress_window = 1 ∧ stressValue ramp.stress_window 0 = 0 ∧
    stressValue ramp.stress_window 1 = 1 ∧ depthValue ramp = 1 ∧ viscosityValue ramp = 1 ∧
    survivingValue surviving = 1 ∧ momentValue moment = 23 / 64 := by
  decide +kernel

private theorem unit_scaled (positive : 0 < (1 : ℝ)) :
    scaledPoint medium 1 positive = medium := by
  apply Subtype.ext
  simp [scaledPoint, medium]

private theorem unit_model_coefficients (c : DriftCoefficients) : modelCoefficients 1 c = c := by
  rcases c with ⟨u, g, ⟨jx, carry⟩, ⟨⟨xr, xi⟩, ⟨zr, zi⟩⟩, s⟩
  simp [modelCoefficients, Navier.Semantics.DriftLoad.speed, Navier.Semantics.DriftLoad.shear,
    Navier.Semantics.DriftLoad.jet, Navier.Semantics.DriftLoad.lift, Navier.Semantics.DriftLoad.surface]

/-- Given the actual emitted success for these exact original words, the
source port theorem supplies the same occupied cell and common row table. -/
theorem occupied_port_of_success (matrixFields : SharpCell) (out : affine_bound.AffineBoundAssessment)
    (actual : affine_bound.evaluate_rising_affine_bound ramp surviving moment = ok (.Ok out)) :
    out = ⟨ramp, surviving, moment⟩ ∧
    PortFamily medium (coefficients medium) 1 (fun _ => 0) (fun _ => stop)
      (fun _ _ => 1 / 2) (fun _ _ => 9) exponent growth := by
  obtain ⟨retained, _meaning⟩ :=
    evaluate_rising_affine_bound_successful ramp surviving moment out actual
  refine ⟨retained, ?_⟩
  subst out
  obtain ⟨duration, density, _, last, depth, viscosity, _, cap⟩ := word_values
  have length : (durationValue ramp.stress_window : ℝ) = 71 / 32 := by
    rw [duration]
    norm_num
  have fixedSpeed : normalizedAffineRampSpeed medium ⟨ramp, surviving, moment⟩ =
      normalizedSpeed medium slope := by
    funext t s
    change Navier.Semantics.DriftRisingRamp.speed medium
        ((stressValue ramp.stress_window 1 : ℝ) /
          ((durationValue ramp.stress_window : ℝ) * medium.1.density))
        t (medium.1.depth * (1 - s)) =
      Navier.Semantics.DriftRisingRamp.speed medium (32 / 71) t (medium.1.depth * (1 - s))
    norm_num [last, length, medium]
  have onePositive : 0 < (1 : ℝ) := by norm_num
  have port := portFamily_of_evaluate_rising_affine_bound (p := medium) onePositive
    (w := fun _ => DriftRisingUnitPort.cell matrixFields) (v := fun _ _ => words)
    (physical := coefficients medium) (cf := coefficients medium)
    ramp surviving moment ⟨ramp, surviving, moment⟩ actual
    (by norm_num [medium, depth]) (by norm_num [medium, density]) (by norm_num [medium, viscosity])
    (fun _ _ => by
      change Icc (0 : ℝ) stop ⊆ Icc 0 (durationValue ramp.stress_window : ℝ)
      rw [length]
      exact Icc_subset_Icc_right (by norm_num [stop]))
    (fun _ _ m along => by
      rw [unit_scaled]
      exact mode_rows m along)
    (fun _ _ => by norm_num [DriftRisingUnitPort.cell, stop])
    (history_rows matrixFields)
    (fun _ _ => by norm_num [words, cap])
    (fun _ _ m along => by
      rw [fixedSpeed]
      exact (physical_premise m along).speedWord)
    (fun _ _ m _ => ae_of_all _ fun t => (unit_model_coefficients (coefficients medium m t)).symm)
    (fun _ _ m along => by rw [unit_scaled]; exact (physical_premise m along).jetWord)
    (fun _ _ m along => by rw [unit_scaled]; exact (physical_premise m along).liftWord)
    (fun _ _ m along => (physical_premise m along).surfaceWord)
  have share : words.weight * (1 + words.ratio) + words.share = (1 / 2 : ℝ) := by norm_num [words]
  simpa only [unit_scaled, DriftRisingUnitPort.cell, share] using port

end
end Navier.DriftRisingMomentPilot.UnitPort

/-- info: 'Navier.DriftRisingMomentPilot.UnitPort.word_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.UnitPort.word_values

/-- info: 'Navier.DriftRisingMomentPilot.UnitPort.occupied_port_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.UnitPort.occupied_port_of_success
