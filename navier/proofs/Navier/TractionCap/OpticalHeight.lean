import Navier.TractionCap.Work
import Navier.Semantics.FreeSurfaceOpticalHeight

/-! Checked stationary radius to terminal uniform physical height.

The successful call retains the exact input. Its returned radius, density,
gravity and horizon enter the bound together. The existing height_upper word
bounds a selected observation and is not used as a uniform height bound here.
Strong/PDE interpretation, both global graph slope admissions and normalized
gravitational coercivity remain independent physical premises. All spatial
conclusions concern only the checked terminal time, not a shutter or prefix.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapStationaryMoments
open Navier.Semantics.FreeSurfaceOpticalHeight
open MeasureTheory Set

namespace Navier.TractionCap.OpticalHeight

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- A stationary candidate is compared with the exact state at the input's
actual checked horizon. No independently mutable terminal-time label occurs. -/
def terminalGraph (w : StationaryWitness) (eta : ℝ → Horizontal → ℝ) : Horizontal → ℝ :=
  eta (ratioValue w.horizon)

/-- Computed from the returned witness: full radius and the same physical
parameters. This is a uniform envelope, separate from the observation word. -/
def uniformUpper (out : Checked) (L0 r : ℝ) (P : NNReal) : ℝ :=
  2 * (P : ℝ) * r + Real.sqrt (fundamentalArea L0) *
    (ratioValue out.witness.radius_upper /
      Real.sqrt (ratioValue out.witness.«parameters».density *
        ratioValue out.witness.«parameters».gravity)) / (Real.sqrt Real.pi * r)

/-- Independent spatial premises for exactly the checked state/time and energy.
The integral is the original Moments.area probability integral after the
physical Euclidean coordinate map. Energy supplies neither slope admission. -/
structure TerminalSpatialPremises (w : StationaryWitness) (e : ℝ → ℝ)
    (eta : ℝ → Horizontal → ℝ) (zeta : Horizontal → ℝ) (L0 r : ℝ) (P : NNReal) : Prop where
  scale_pos : 0 < L0
  radius_pos : 0 < r
  radius_period : r ≤ Real.pi * L0
  actual_slope : LipschitzWith P (terminalGraph w eta)
  candidate_slope : LipschitzWith P zeta
  actual_periodic : PeriodicPhysical L0 (terminalGraph w eta)
  candidate_periodic : PeriodicPhysical L0 zeta
  height_coercivity : ratioValue w.«parameters».density * ratioValue w.«parameters».gravity *
    (∫ x, (terminalGraph w eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) ≤
      e (ratioValue w.horizon)

theorem uniformUpper_nonnegative (out : Checked) (L0 : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (P : NNReal) : 0 ≤ uniformUpper out L0 r P := by
  unfold uniformUpper
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.coe_nonneg) hr)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (ratio_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) hr))

/-- Success binds every returned word to the original input, independently of
whether the scalar observation-tolerance decision is Inconclusive. -/
theorem returned_input_identity (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out)) : out.witness = w :=
  (check_success w out called).1

/-- The physical energy normalization is proved, not a caller-supplied label. -/
theorem TerminalSpatialPremises.physical_square_integral
    {w : StationaryWitness} {e : ℝ → ℝ} {eta : ℝ → Horizontal → ℝ}
    {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P) :
    (∫ x, (terminalGraph w eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) =
      (fundamentalArea L0)⁻¹ * ∫ X in physicalCell L0, (terminalGraph w eta X - zeta X) ^ 2 :=
  normalized_integral_eq_physicalCell spatial.scale_pos
    (fun X => (terminalGraph w eta X - zeta X) ^ 2)

/-- The actual emitted checker return and its sound radius imply uniform
height at exactly the checked horizon, under the named independent premises. -/
theorem checked_uniform_height (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot : ℝ → ℝ} (evolution : EvolutionPremises w e edot)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P) :
    ∀ X, |terminalGraph w eta X - zeta X| ≤ uniformUpper out L0 r P := by
  have checked := check_success w out called
  have radius := checked_radius_bound w out called evolution
  rw [checked.1] at radius
  have bound := uniform_height_of_sqrt_energy spatial.scale_pos spatial.radius_pos spatial.radius_period
    checked.2.2.2.density_pos checked.2.2.2.gravity_pos
    (terminalGraph w eta) zeta P spatial.actual_slope spatial.candidate_slope
    spatial.actual_periodic spatial.candidate_periodic spatial.height_coercivity radius
  simpa only [uniformUpper, checked.1] using bound

/-- Signed work, trace and Korn compose with the same checked input before the
terminal spatial admission is applied. Their physical meaning stays explicit. -/
theorem checked_uniform_height_of_trace_korn (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot D W V Vz Eps Tn : ℝ → ℝ} (work_premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work : ∀ t ∈ Ioo 0 (ratioValue w.horizon), |W t| ≤ ratioValue w.defect_cap * Tn t)
    {eta : ℝ → Horizontal → ℝ} {zeta : Horizontal → ℝ} {L0 r : ℝ} {P : NNReal}
    (spatial : TerminalSpatialPremises w e eta zeta L0 r P) :
    ∀ X, |terminalGraph w eta X - zeta X| ≤ uniformUpper out L0 r P :=
  checked_uniform_height w out called
    (work_premises.toEvolutionPremises_of_trace_korn out called norms work) spatial

end

end Navier.TractionCap.OpticalHeight

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.TractionCap.OpticalHeight.terminalGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.terminalGraph

/-- info: 'Navier.TractionCap.OpticalHeight.uniformUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.uniformUpper

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.mk

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.rec

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.recOn

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.casesOn

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.scale_pos

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_pos

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.radius_period

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_slope

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_slope

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.actual_periodic

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.candidate_periodic

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.height_coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.height_coercivity

/-- info: 'Navier.TractionCap.OpticalHeight.uniformUpper_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.uniformUpper_nonnegative

/-- info: 'Navier.TractionCap.OpticalHeight.returned_input_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.returned_input_identity

/-- info: 'Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.physical_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.TerminalSpatialPremises.physical_square_integral

/-- info: 'Navier.TractionCap.OpticalHeight.checked_uniform_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.checked_uniform_height

/-- info: 'Navier.TractionCap.OpticalHeight.checked_uniform_height_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.OpticalHeight.checked_uniform_height_of_trace_korn
