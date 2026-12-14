import Navier.Semantics.DriftRisingRampUnitCell
import Navier.Semantics.DriftAffineKernelBound
import Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute

/-! One occupied port cell for the unit rising ramp, with exact dyadic rate
and history words. The matrix-basis fields of the generic cell are carried
through unaltered, since this statement uses the moment rows. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort

open Set MeasureTheory
open Navier.Semantics
open FreeSurfaceModeFamily (Point waveSquare waveNumber_sq restoringWeight)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open DriftRisingRamp (normalizedSpeed profileCoefficients ae_speedOf_profileCoefficients)
open DriftRisingRampUnitCell (slope coefficients)
open DriftLoad (windWave)
open DriftMomentRows (MomentCellPremise)
open DriftSharpMeaning (SharpBasis SharpCell)
open DriftSharpKernel (SharpHistoryRows)
open DriftMomentRoute (MomentWords portFamily_of_moment)
open DriftPortFamily (PortFamily)
open ModalCandidate (frequency)

set_option autoImplicit false

noncomputable section

/-- Unit depth, density and viscosity with unit gravity and surface tension. -/
def medium : Point :=
  ⟨⟨1, 1, 1, 1, 1⟩, by constructor <;> norm_num⟩

/-- The end of the occupied cell in the original ramp window. -/
def stop : ℝ := 1 / 256

/-- The common directed words used for modes zero and two. -/
def words : MomentWords where
  weight := 1 / 8
  share := 1 / 4
  ratio := 1
  moment := 23 / 64
  trace := 3
  jet := 9 / 64
  lift := 10
  surface := 1 / 64
  main := 55 / 64
  curve := 25 / 8
  jetRate := 1 / 4
  liftRate := 4
  surfaceRate := 1 / 1024
  small := 15 / 2

private theorem windwise_parameters (m : Fin 3) (along : m ≠ 1) :
    windWave (frequency m) = 1 ∧ (waveSquare (frequency m) = 1 ∨ waveSquare (frequency m) = 5) := by
  fin_cases m
  · norm_num [windWave, waveSquare, frequency, waveX, waveY]
  · exact (along rfl).elim
  · norm_num [windWave, waveSquare, frequency, waveX, waveY]

/-- The affine cap supplies every checked semantic mode row on the occupied cell. -/
theorem mode_rows (m : Fin 3) (along : m ≠ 1) : words.Rows medium (frequency m) 9 := by
  obtain ⟨wind, q | q⟩ := windwise_parameters m along
  all_goals
    constructor <;> norm_num [words, medium, restoringWeight, waveNumber_sq, wind, q]

/-- With the other words held fixed, the half cap cannot pass the main rate row. -/
theorem half_refused (m : Fin 3) (along : m ≠ 1) :
    ¬ ({words with moment := 1 / 2} : MomentWords).Rows medium (frequency m) 9 := by
  intro half
  have main := half.main
  have wind := (windwise_parameters m along).1
  norm_num [words, medium, wind] at main

/-- The common cell endpoints and mode rates for the moment history.
The argument supplies unused fields of the generic matrix cell carrier. -/
def cell (matrixFields : SharpCell) : SharpCell :=
  { matrixFields with
    start := 0
    stop := stop
    jet := fun _ => words.jetRate
    coupling := fun _ => words.liftRate
    surface := fun _ => words.surfaceRate
    rate := fun _ => 9 }

def exponent : ℝ := 9 / 256

def growth : ℝ := 17 / 16

/-- Zero reserve and the exact product of the mode rate and the positive duration. -/
theorem history_rows (matrixFields : SharpCell) :
    SharpHistoryRows (fun _ => cell matrixFields) 1 0 exponent growth := by
  constructor
  · decide
  · rfl
  · intro n hn
    omega
  · norm_num
  · norm_num [exponent]
  · norm_num [growth]
  · norm_num [cell, exponent, stop, Finset.sum_range_succ]
  · norm_num [exponent]
  · norm_num [exponent, growth]

/-- The shorter cell meets the existing unit-medium matrix window at equality.
The longer interval used to establish the norm caps exceeds that window. -/
theorem matrix_window {b : SharpBasis} (depth : b.depth = 1) (nu : b.kinematic = 1) :
    256 * (b.kinematic * stop) = b.depth ^ 2 ∧
    ¬ 256 * (b.kinematic * DriftRisingRampUnitCell.cellEnd) ≤ b.depth ^ 2 := by
  norm_num [depth, nu, stop, DriftRisingRampUnitCell.cellEnd]

private theorem within_original :
    Icc (0 : ℝ) stop ⊆ Icc 0 (71 / 32) :=
  Icc_subset_Icc_right (by norm_num [stop])

private theorem within_norm_cell :
    Icc (0 : ℝ) stop ⊆ Icc 0 DriftRisingRampUnitCell.cellEnd :=
  Icc_subset_Icc_right (by norm_num [stop, DriftRisingRampUnitCell.cellEnd])

/-- The actual physical profile supplies all five analytic premises of the
semantic moment cell. The moment uses the original duration and terminal stress. -/
theorem physical_premise (m : Fin 3) (along : m ≠ 1) :
    MomentCellPremise medium (frequency m) (coefficients medium m) (normalizedSpeed medium slope)
      0 stop words.moment words.jet words.lift words.surface := by
  have speed := ae_speedOf_profileCoefficients medium 1 (frequency m) slope
    (first := 0) (last := stop) le_rfl
  have original := DriftAffineKernelBound.unit_ramp_moment medium rfl rfl rfl
  have moment : ∀ᵐ t ∂timeMeasure 0 stop,
      DriftShearNative.nativeMoment medium.1.depth (normalizedSpeed medium slope t) ≤ words.moment := by
    refine (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun t ht => ?_
    have value := original t (within_original ht)
    have slopeEq : (1 : ℝ) / ((71 / 32) * medium.1.density) = slope := by
      change (1 : ℝ) / ((71 / 32) * 1) = 32 / 71
      norm_num
    rw [slopeEq] at value
    exact value
  have bounds := ae_restrict_of_ae_restrict_of_subset within_norm_cell
    (DriftRisingRampUnitCell.cell_bounds medium rfl rfl rfl m along)
  exact ⟨speed, moment, bounds.mono (fun _ h => h.1), bounds.mono (fun _ h => h.2.1),
    bounds.mono (fun _ h => h.2.2)⟩

/-- A real, positive-length moment port supplied by the same physical ramp
and the checked affine, mode and history bounds. -/
theorem occupied_port (matrixFields : SharpCell) :
    PortFamily medium (coefficients medium) 1 (fun _ => 0) (fun _ => stop)
      (fun _ _ => 1 / 2) (fun _ _ => 9) exponent growth := by
  have port := portFamily_of_moment (w := fun _ => cell matrixFields) (v := fun _ _ => words)
    (speed := fun _ => normalizedSpeed medium slope) (cf := coefficients medium)
    (fun _ _ m along => mode_rows m along) (fun _ _ => by norm_num [cell, stop])
    (history_rows matrixFields) (fun _ _ m along => physical_premise m along)
  have share : words.weight * (1 + words.ratio) + words.share = (1 / 2 : ℝ) := by norm_num [words]
  simpa only [cell, share] using port

end
end Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.mode_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.mode_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.half_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.half_refused

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.history_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.history_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.matrix_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.matrix_window

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.physical_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.physical_premise

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.occupied_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRisingUnitPort.occupied_port
