import Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort
import Navier.Semantics.DriftNearUniformMeasurableRamp
import Navier.Semantics.DriftNearUniformNativeSpeed

/-! The native moment of the same measurable unit ramp and its conditional occupied port. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort

open Set MeasureTheory
open Navier.Semantics
open DriftLoad (DriftCoefficients shear jet lift surface)
open DriftMomentRows (MomentCellPremise)
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformMeasurableRamp (exists_one_percent_ramp_decision)
open DriftNearUniformNativeSpeed
  (anchoredSpeed reflectedShear speedOf_anchoredSpeed nativeMoment_anchored_eq)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open DriftPort (SpeedOf jetKernel liftNorm)
open DriftSharpMeaning (SharpCell)
open DriftShearBound (profileMoment)
open DriftShearNative (nativeMoment nativeMoment_eq)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceVertical (unitMeasure)
open DriftMomentRoute (portFamily_of_moment)
open DriftPortFamily (PortFamily)
open DriftRisingUnitPort (medium stop words exponent growth mode_rows history_rows)
open ModalCandidate (frequency)

set_option autoImplicit false

noncomputable section

/-- The unit-depth native speed at the original time, with the surface at one. -/
def reflectedSpeed (U : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := U t (1 - s)

/-- Reflection changes only the depth coordinate of the same physical moment. -/
theorem nativeMoment_reflected (U : ℝ → ℝ → ℝ) (t : ℝ) :
    nativeMoment medium.1.depth (reflectedSpeed U t) = profileMoment 1 (U t) := by
  change nativeMoment 1 (reflectedSpeed U t) = profileMoment 1 (U t)
  simp only [nativeMoment_eq, reflectedSpeed, div_one, sub_sub_cancel]

/-- The measurable unit ramp supplies the strict native moment word on the
original closed time window, with no change to its forcing or weak trace. -/
theorem exists_one_percent_native_moment {K : ℝ → ℝ → ℝ}
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure 1 (71 / 32)))
    (band : ∀ᵐ p ∂prefixMeasure 1 (71 / 32), K p.1 p.2 ∈ Icc (99 / 100) (101 / 100)) :
    ∃ (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution 1 (71 / 32) (by norm_num) U Uy K (fun t => t / (71 / 32))),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 (71 / 32),
        (∫ y in (0 : ℝ)..1, U t y) ≤ 50 / 99 ∧
        nativeMoment medium.1.depth (reflectedSpeed U t) ≤ 1250 / 9801 ∧
        nativeMoment medium.1.depth (reflectedSpeed U t) < words.moment := by
  obtain ⟨U, Uy, solution, rest, bounds⟩ := exists_one_percent_ramp_decision measurable band
  refine ⟨U, Uy, solution, rest, ?_⟩
  intro t ht
  simpa only [nativeMoment_reflected, show words.moment = 23 / 64 from rfl] using bounds t ht

/-- The remaining checks use one coefficient path for the same reflected
velocity on the occupied cell. The stored speed and surface value retain
the link to that velocity. -/
structure OccupiedProfileWords (U : ℝ → ℝ → ℝ) (m : Fin 3) (c : ℝ → DriftCoefficients) : Prop where
  speedWord : ∀ᵐ t ∂timeMeasure 0 stop,
    ((DriftLoad.speed (c t) : ℝ → ℝ) =ᵐ[unitMeasure] reflectedSpeed U t) ∧
      SpeedOf medium (shear (c t)) (reflectedSpeed U t)
  jetWord : ∀ᵐ t ∂timeMeasure 0 stop,
    ‖jetKernel medium (frequency m) (jet (c t))‖ ≤ words.jet
  liftWord : ∀ᵐ t ∂timeMeasure 0 stop,
    liftNorm medium (frequency m) (lift (c t)) ≤ words.lift
  surfaceWord : ∀ᵐ t ∂timeMeasure 0 stop,
    surface (c t) = reflectedSpeed U t 1 ∧ |reflectedSpeed U t 1| ≤ words.surface

private theorem occupied_within_window : Icc (0 : ℝ) stop ⊆ Icc 0 (71 / 32) :=
  Icc_subset_Icc_right (by norm_num [stop])

private theorem occupied_port_of_cell_premises (matrixFields : SharpCell)
    {u : ℝ → ℝ → ℝ} {cf : Fin 3 → ℝ → DriftCoefficients}
    (premise : ∀ m : Fin 3, m ≠ 1 →
      MomentCellPremise medium (frequency m) (cf m) u 0 stop
        words.moment words.jet words.lift words.surface) :
    PortFamily medium cf 1 (fun _ => 0) (fun _ => stop)
      (fun _ _ => 1 / 2) (fun _ _ => 9) exponent growth := by
  have port := portFamily_of_moment (w := fun _ => DriftRisingUnitPort.cell matrixFields) (v := fun _ _ => words)
    (speed := fun _ => u) (cf := cf)
    (fun _ _ m along => mode_rows m along) (fun _ _ => by norm_num [DriftRisingUnitPort.cell, stop])
    (history_rows matrixFields) (fun _ _ m along => premise m along)
  have share : words.weight * (1 + words.ratio) + words.share = (1 / 2 : ℝ) := by norm_num [words]
  simpa only [DriftRisingUnitPort.cell, share] using port

/-- The contained occupied cell uses the checked unit mode and history
rows. Its moment comes from the original ramp of the same speed, while
the remaining coefficient words are supplied on that cell. -/
theorem occupied_port_of_reflected_moment (matrixFields : SharpCell)
    {U : ℝ → ℝ → ℝ} {cf : Fin 3 → ℝ → DriftCoefficients}
    (moment : ∀ t ∈ Icc 0 (71 / 32), nativeMoment medium.1.depth (reflectedSpeed U t) ≤ words.moment)
    (profile : ∀ m : Fin 3, m ≠ 1 → OccupiedProfileWords U m (cf m)) :
    PortFamily medium cf 1 (fun _ => 0) (fun _ => stop)
      (fun _ _ => 1 / 2) (fun _ _ => 9) exponent growth := by
  have cellMoment : ∀ᵐ t ∂timeMeasure 0 stop,
      nativeMoment medium.1.depth (reflectedSpeed U t) ≤ words.moment :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => moment t (occupied_within_window ht)
  refine occupied_port_of_cell_premises matrixFields (u := reflectedSpeed U) fun m along => ?_
  have actual := profile m along
  refine ⟨actual.speedWord.mono (fun _ h => h.2), cellMoment, actual.jetWord, actual.liftWord, ?_⟩
  exact actual.surfaceWord.mono fun _ h => by rw [h.1]; exact h.2

/-- The weak slab supplies the anchored native speed, its signed shear and
its own physical moment on the occupied cell. The stored coefficient path
must agree with these fields and supply its jet, lift and surface checks. -/
theorem occupied_port_of_anchored_slab (matrixFields : SharpCell)
    {U Uy K : ℝ → ℝ → ℝ} {cf : Fin 3 → ℝ → DriftCoefficients}
    (solution : WeakSlabSolution medium.1.depth (71 / 32) medium.2.depth.le U Uy K
      (fun t => t / (71 / 32)))
    (moment : ∀ t ∈ Icc 0 (71 / 32), profileMoment medium.1.depth (U t) ≤ words.moment)
    (stored : ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure 0 stop,
      ((DriftLoad.speed (cf m t) : ℝ → ℝ) =ᵐ[unitMeasure]
        anchoredSpeed medium.1.depth (solution.slope t)) ∧
      shear (cf m t) = reflectedShear medium.2.depth (solution.slope t))
    (jetWord : ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure 0 stop,
      ‖jetKernel medium (frequency m) (jet (cf m t))‖ ≤ words.jet)
    (liftWord : ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure 0 stop,
      liftNorm medium (frequency m) (lift (cf m t)) ≤ words.lift)
    (surfaceWord : ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure 0 stop,
      surface (cf m t) = anchoredSpeed medium.1.depth (solution.slope t) 1 ∧
      |anchoredSpeed medium.1.depth (solution.slope t) 1| ≤ words.surface) :
    PortFamily medium cf 1 (fun _ => 0) (fun _ => stop)
      (fun _ _ => 1 / 2) (fun _ _ => 9) exponent growth := by
  let u (t : ℝ) := anchoredSpeed medium.1.depth (solution.slope t)
  have inside : ∀ᵐ t ∂timeMeasure 0 (71 / 32), t ∈ Icc 0 (71 / 32) :=
    ae_restrict_mem measurableSet_Icc
  have fullMoment : ∀ᵐ t ∂timeMeasure 0 (71 / 32), nativeMoment medium.1.depth (u t) ≤ words.moment := by
    filter_upwards [inside, nativeMoment_anchored_eq medium solution] with t ht same
    exact same.le.trans (moment t ht)
  have cellMoment : ∀ᵐ t ∂timeMeasure 0 stop, nativeMoment medium.1.depth (u t) ≤ words.moment :=
    ae_restrict_of_ae_restrict_of_subset occupied_within_window fullMoment
  refine occupied_port_of_cell_premises matrixFields (u := u) fun m along => ?_
  refine ⟨?_, cellMoment, jetWord m along, liftWord m along, ?_⟩
  · exact (stored m along).mono fun t data => by
      rw [data.2]
      exact speedOf_anchoredSpeed medium (solution.slope t)
  · exact (surfaceWord m along).mono fun _ data => by rw [data.1]; exact data.2

end
end Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.nativeMoment_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.nativeMoment_reflected

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.exists_one_percent_native_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.exists_one_percent_native_moment

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.occupied_port_of_reflected_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.occupied_port_of_reflected_moment

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.occupied_port_of_anchored_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftNearUniformUnitPort.occupied_port_of_anchored_slab
