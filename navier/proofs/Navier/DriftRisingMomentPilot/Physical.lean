import Navier.DriftRisingMomentPilot.Meaning
import Navier.Semantics.DriftSurvivingMoment
import Navier.Semantics.DriftMomentRows
import Navier.Semantics.DriftSharpMeaning

/-! A successful emitted arithmetic assessment for the concrete rising image profile. -/

open Aeneas Aeneas.Std Result

namespace Navier.DriftRisingMomentPilot

open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.DriftBaseWindowPilot (durationValue densityValue stressValue momentValue)
open Navier.Semantics
open Navier.Semantics.FreeSurfaceModeFamily (Point Frequency)
open Navier.Semantics.DriftSharpMeaning (SharpCell)
open Navier.Semantics.DriftLoad
open Navier.Semantics.DriftPort
open Navier.Semantics.DriftMomentRows (MomentCellPremise)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Set MeasureTheory

set_option autoImplicit false

/-- The returned moment bounds the actual normalized constant-viscosity rising
profile at every time in the original window when its medium matches the retained words. -/
theorem nativeMoment_le_of_evaluate_rising_moment (p : Point)
    (ramp : RisingRampWords) (surviving : SurvivingUpperWords) (moment : MomentUpperWords)
    (out : RisingMomentAssessment)
    (actual : evaluate_rising_moment ramp surviving moment = ok (.Ok out))
    (depth : p.1.depth = (depthValue out.ramp : ℝ))
    (density : p.1.density = (densityValue out.ramp.stress_window : ℝ))
    (viscosity : p.1.viscosity = (viscosityValue out.ramp : ℝ)) :
    let T := (durationValue out.ramp.stress_window : ℝ)
    let last := (stressValue out.ramp.stress_window 1 : ℝ)
    let a := last / (T * (densityValue out.ramp.stress_window : ℝ))
    ∀ t ∈ Set.Icc 0 T,
      DriftShearNative.nativeMoment p.1.depth
        (fun s => DriftRisingRamp.speed p a t (p.1.depth * (1 - s))) ≤ (momentValue out.moment : ℝ) := by
  obtain ⟨rfl, data⟩ := evaluate_rising_moment_successful ramp surviving moment out actual
  dsimp only
  rw [← density]
  refine DriftRisingRamp.nativeMoment_le_rising_words p (Ihi := (survivingValue surviving : ℝ))
    (by exact_mod_cast data.duration_pos) (by exact_mod_cast data.last_nonneg) ?_ ?_
  · rw [depth, viscosity]
    exact_mod_cast data.surviving_le
  · exact_mod_cast data.moment_le

/-- The emitted assessment bounds the normalized ramp throughout each contained port cell. -/
theorem port_moment_of_evaluate_rising_moment (p : Point) {M : ℕ} {w : ℕ → SharpCell}
    (ramp : RisingRampWords) (surviving : SurvivingUpperWords) (moment : MomentUpperWords)
    (out : RisingMomentAssessment)
    (actual : evaluate_rising_moment ramp surviving moment = ok (.Ok out))
    (depth : p.1.depth = (depthValue out.ramp : ℝ))
    (density : p.1.density = (densityValue out.ramp.stress_window : ℝ))
    (viscosity : p.1.viscosity = (viscosityValue out.ramp : ℝ))
    (within : ∀ c < M, Icc (w c).start (w c).stop ⊆ Icc 0 (durationValue out.ramp.stress_window : ℝ)) :
    let T := (durationValue out.ramp.stress_window : ℝ)
    let last := (stressValue out.ramp.stress_window 1 : ℝ)
    let a := last / (T * p.1.density)
    ∀ c < M, ∀ t ∈ Icc (w c).start (w c).stop,
      DriftShearNative.nativeMoment p.1.depth
        (fun s => DriftRisingRamp.speed p a t (p.1.depth * (1 - s))) ≤ (momentValue out.moment : ℝ) := by
  dsimp only
  intro c hc t ht
  rw [density]
  exact nativeMoment_le_of_evaluate_rising_moment p ramp surviving moment out actual depth density viscosity
    t (within c hc ht)

/-- The emitted moment supplies the same normalized speed's cell premise with the other port words. -/
theorem momentCell_of_evaluate_rising_moment (p : Point) (k : Frequency) {w : SharpCell}
    {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ} {J C s : ℝ}
    (ramp : RisingRampWords) (surviving : SurvivingUpperWords) (moment : MomentUpperWords)
    (out : RisingMomentAssessment)
    (actual : evaluate_rising_moment ramp surviving moment = ok (.Ok out))
    (depth : p.1.depth = (depthValue out.ramp : ℝ))
    (density : p.1.density = (densityValue out.ramp.stress_window : ℝ))
    (viscosity : p.1.viscosity = (viscosityValue out.ramp : ℝ))
    (within : Icc w.start w.stop ⊆ Icc 0 (durationValue out.ramp.stress_window : ℝ))
    (same : ∀ᵐ t ∂timeMeasure w.start w.stop, ∀ z ∈ Icc (0 : ℝ) 1, u t z = DriftRisingRamp.speed p
      ((stressValue out.ramp.stress_window 1 : ℝ) / ((durationValue out.ramp.stress_window : ℝ) * p.1.density))
      t (p.1.depth * (1 - z)))
    (speed : ∀ᵐ t ∂timeMeasure w.start w.stop, SpeedOf p (shear (c t)) (u t))
    (jetWord : ∀ᵐ t ∂timeMeasure w.start w.stop, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure w.start w.stop, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure w.start w.stop, |surface (c t)| ≤ s) :
    MomentCellPremise p k c u w.start w.stop (momentValue out.moment : ℝ) J C s where
  speedWord := speed
  momentWord := by
    have onCell : ∀ᵐ t ∂timeMeasure w.start w.stop, t ∈ Icc w.start w.stop :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [onCell, same] with t ht sameSpeed
    have bound := nativeMoment_le_of_evaluate_rising_moment p ramp surviving moment out actual depth density viscosity
      t (within ht)
    rw [← density] at bound
    unfold DriftShearNative.nativeMoment at bound ⊢
    convert bound using 2
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [sameSpeed z (by simpa only [uIcc_of_le zero_le_one] using hz)]
  jetWord := jetWord
  liftWord := liftWord
  surfaceWord := surfaceWord

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.nativeMoment_le_of_evaluate_rising_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.nativeMoment_le_of_evaluate_rising_moment

/-- info: 'Navier.DriftRisingMomentPilot.port_moment_of_evaluate_rising_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.port_moment_of_evaluate_rising_moment

/-- info: 'Navier.DriftRisingMomentPilot.momentCell_of_evaluate_rising_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.momentCell_of_evaluate_rising_moment
