import Navier.DriftRisingMomentPilot.Physical
import Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute

/-! The original rising-ramp moment word as a supplier for the checked model port history. -/

open Aeneas Aeneas.Std Result

namespace Navier.DriftRisingMomentPilot

open Set MeasureTheory
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.DriftBaseWindowPilot (durationValue densityValue stressValue momentValue)
open Navier.Semantics
open Navier.Semantics.FreeSurfaceModeFamily (Point)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftSharpMeaning (SharpCell)
open Navier.FreeSurface.PiecewiseCharge
open PhysicalModeAdapter DriftAllowanceRows DriftSharpKernel DriftPortFamily DriftMomentRoute
open ModalCandidate (frequency)

set_option autoImplicit false

/-- The exact physical speed at normalized depth for the retained ramp and matched medium. -/
noncomputable def normalizedRampSpeed (p : Point) (out : RisingMomentAssessment) (t s : ℝ) : ℝ :=
  DriftRisingRamp.speed p
    ((stressValue out.ramp.stress_window 1 : ℝ) /
      ((durationValue out.ramp.stress_window : ℝ) * p.1.density))
    t (p.1.depth * (1 - s))

/-- Lift one physical moment bound to the scaled model history. -/
theorem portFamily_of_window_moment {p : Point} {k0 : ℝ} (scale : 0 < k0)
    {M : ℕ} {w : ℕ → SharpCell} {v : ℕ → Fin 3 → MomentWords}
    {physical cf : Fin 3 → ℝ → DriftCoefficients} {reserve X G stop cap : ℝ} (u : ℝ → ℝ → ℝ)
    (physicalMoment : ∀ t ∈ Icc 0 stop, DriftShearNative.nativeMoment p.1.depth (u t) ≤ cap)
    (within : ∀ c, c < M → Icc (w c).start (w c).stop ⊆ Icc 0 stop)
    (cells : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      (v c m).Rows (scaledPoint p k0 scale) (frequency m) ((w c).rate m))
    (interval : ∀ c, c < M → (w c).start ≤ (w c).stop)
    (history : SharpHistoryRows w M reserve X G)
    (modelMoment : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      k0 ^ 4 * cap ≤ (v c m).moment)
    (speed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        SpeedOf p (shear (physical m t)) (u t))
    (aligned : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, cf m t = modelCoefficients k0 (physical m t))
    (jetWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        ‖jetKernel (scaledPoint p k0 scale) (frequency m) (jet (cf m t))‖ ≤ (v c m).jet)
    (liftWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        liftNorm (scaledPoint p k0 scale) (frequency m) (lift (cf m t)) ≤ (v c m).lift)
    (surfaceWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, |surface (cf m t)| ≤ (v c m).surface) :
    PortFamily (scaledPoint p k0 scale) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun c m => (v c m).weight * (1 + (v c m).ratio) + (v c m).share)
      (fun c m => (w c).rate m) X G := by
  refine portFamily_of_moment (speed := fun _ t s => k0 * u t s)
    cells interval history fun c hc m along => ?_
  have bound : ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      DriftShearNative.nativeMoment p.1.depth (u t) ≤ cap :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => physicalMoment t (within c hc ht)
  have model := momentPremise_scaled p k0 scale ((speed c hc m along).and bound) (aligned c hc m along)
  exact ⟨model.mono (fun _ h => h.1), model.mono (fun _ h => h.2.trans (modelMoment c hc m along)),
    jetWord c hc m along, liftWord c hc m along, surfaceWord c hc m along⟩

/-- One successful original-word assessment supplies the same ramp across every contained cell. -/
theorem portFamily_of_evaluate_rising_moment {p : Point} {k0 : ℝ} (scale : 0 < k0)
    {M : ℕ} {w : ℕ → SharpCell} {v : ℕ → Fin 3 → MomentWords}
    {physical cf : Fin 3 → ℝ → DriftCoefficients} {reserve X G : ℝ}
    (ramp : RisingRampWords) (surviving : SurvivingUpperWords) (moment : MomentUpperWords)
    (out : RisingMomentAssessment)
    (actual : evaluate_rising_moment ramp surviving moment = ok (.Ok out))
    (depth : p.1.depth = (depthValue out.ramp : ℝ))
    (density : p.1.density = (densityValue out.ramp.stress_window : ℝ))
    (viscosity : p.1.viscosity = (viscosityValue out.ramp : ℝ))
    (within : ∀ c, c < M → Icc (w c).start (w c).stop ⊆
      Icc 0 (durationValue out.ramp.stress_window : ℝ))
    (cells : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      (v c m).Rows (scaledPoint p k0 scale) (frequency m) ((w c).rate m))
    (interval : ∀ c, c < M → (w c).start ≤ (w c).stop)
    (history : SharpHistoryRows w M reserve X G)
    (modelMoment : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      k0 ^ 4 * (momentValue out.moment : ℝ) ≤ (v c m).moment)
    (speed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        SpeedOf p (shear (physical m t)) (normalizedRampSpeed p out t))
    (aligned : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, cf m t = modelCoefficients k0 (physical m t))
    (jetWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        ‖jetKernel (scaledPoint p k0 scale) (frequency m) (jet (cf m t))‖ ≤ (v c m).jet)
    (liftWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
        liftNorm (scaledPoint p k0 scale) (frequency m) (lift (cf m t)) ≤ (v c m).lift)
    (surfaceWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, |surface (cf m t)| ≤ (v c m).surface) :
    PortFamily (scaledPoint p k0 scale) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun c m => (v c m).weight * (1 + (v c m).ratio) + (v c m).share)
      (fun c m => (w c).rate m) X G := by
  have bound : ∀ t ∈ Icc 0 (durationValue out.ramp.stress_window : ℝ),
      DriftShearNative.nativeMoment p.1.depth (normalizedRampSpeed p out t) ≤
        (momentValue out.moment : ℝ) := by
    intro t ht
    unfold normalizedRampSpeed
    rw [density]
    exact nativeMoment_le_of_evaluate_rising_moment p ramp surviving moment out actual depth density viscosity t ht
  exact portFamily_of_window_moment scale (normalizedRampSpeed p out)
    bound within cells interval history modelMoment speed aligned jetWord liftWord surfaceWord

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.portFamily_of_window_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.portFamily_of_window_moment

/-- info: 'Navier.DriftRisingMomentPilot.portFamily_of_evaluate_rising_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.portFamily_of_evaluate_rising_moment
