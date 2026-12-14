import Navier.TractionCap.SignedNormalWork
import Navier.Semantics.TractionCapStationaryFootprint

/-! The centered unit-disk footprint interpretation of the two signed-normal
source anchors. The same supplied height at the checked horizon defines the
height error against the fixed nonlinear candidate. The disk norm is proved;
gravitational energy coercivity, the physical work/trace/Korn ledger, exact
graph/PDE interpretation and initial admission remain independent premises.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.TractionCap.SignedNormalAnchors Navier.TractionCap.SignedNormalWork
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapStationary
open Navier.Semantics.TractionCapStationaryMoments Navier.Semantics.TractionCapStationaryFootprint
open MeasureTheory

namespace Navier.TractionCap.SignedNormalFootprint

set_option autoImplicit false

noncomputable section

/-- The terminal error uses the same height field as the boundary work and the
same horizon word as the accepted source witness. -/
def heightError (w : StationaryWitness) (height : ℝ → Point → ℝ) : Point → ℝ :=
  fun x => height (ratioValue w.horizon) x - candidate x

/-- Derive the observation premise from the proved physical disk norm and
explicit gravitational coercivity, rather than assuming observation energy. -/
theorem observation_energy
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    (values : Values w y0 q radius heightUpper) {e : ℝ → ℝ} (height : ℝ → Point → ℝ)
    (error_mem : MemLp (heightError w height) 2 area)
    (height_coercivity : ratioValue w.«parameters».density * ratioValue w.«parameters».gravity *
      (∫ x, heightError w height x ^ 2 ∂area) ≤ e (ratioValue w.horizon)) :
    observation (heightError w height) ^ 2 * ratioValue w.«parameters».density *
      ratioValue w.«parameters».gravity ≤ ratioValue w.observation_norm_squared *
        e (ratioValue w.horizon) := by
  have bound := observation_energy_bound (heightError w height) error_mem
    (ratio_nonneg w.«parameters».density) (ratio_nonneg w.«parameters».gravity) height_coercivity
  simpa only [values.observation_norm_squared, observationNormSquared] using bound

private theorem height_bound
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (values : Values w y0 q radius heightUpper) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (premises : WorkPremises w e edot D W) (norms : TraceKornPremises w e D V Vz Eps Tn)
    (boundary : BoundaryPremises w W Tn height slope vTop)
    (error_mem : MemLp (heightError w height) 2 area)
    (height_coercivity : ratioValue w.«parameters».density * ratioValue w.«parameters».gravity *
      (∫ x, heightError w height x ^ 2 ∂area) ≤ e (ratioValue w.horizon)) :
    |observation (heightError w height)| ≤ ratioValue out.witness.height_upper := by
  exact checked_height_bound w out called
    (boundary.toEvolutionPremises values out called premises norms)
    (observation_energy values height error_mem height_coercivity)

private theorem strict_accuracy
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (values : Values w y0 q radius heightUpper) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (below : out.accuracy = .BelowTolerance)
    (premises : WorkPremises w e edot D W) (norms : TraceKornPremises w e D V Vz Eps Tn)
    (boundary : BoundaryPremises w W Tn height slope vTop)
    (error_mem : MemLp (heightError w height) 2 area)
    (height_coercivity : ratioValue w.«parameters».density * ratioValue w.«parameters».gravity *
      (∫ x, heightError w height x ^ 2 ∂area) ≤ e (ratioValue w.horizon)) :
    |observation (heightError w height)| < ratioValue out.witness.tolerance := by
  exact checked_strict_accuracy w out called below
    (boundary.toEvolutionPremises values out called premises norms)
    (observation_energy values height error_mem height_coercivity)

/-- The exact returned height word for the zero-initial source anchor. -/
theorem zero_height_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises zeroInput e edot D W)
    (norms : TraceKornPremises zeroInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises zeroInput W Tn height slope vTop)
    (error_mem : MemLp (heightError zeroInput height) 2 area)
    (height_coercivity : ratioValue zeroInput.«parameters».density * ratioValue zeroInput.«parameters».gravity *
      (∫ x, heightError zeroInput height x ^ 2 ∂area) ≤ e (ratioValue zeroInput.horizon)) :
    |observation (heightError zeroInput height)| ≤ ratioValue zeroInput.height_upper := by
  exact height_bound zero_values ⟨zeroInput, .BelowTolerance⟩ zero_source_success
    premises norms boundary error_mem height_coercivity

/-- The exact returned height word for the supplied positive initial budget. -/
theorem positive_height_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises positiveInput e edot D W)
    (norms : TraceKornPremises positiveInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises positiveInput W Tn height slope vTop)
    (error_mem : MemLp (heightError positiveInput height) 2 area)
    (height_coercivity : ratioValue positiveInput.«parameters».density * ratioValue positiveInput.«parameters».gravity *
      (∫ x, heightError positiveInput height x ^ 2 ∂area) ≤ e (ratioValue positiveInput.horizon)) :
    |observation (heightError positiveInput height)| ≤ ratioValue positiveInput.height_upper := by
  exact height_bound positive_values ⟨positiveInput, .BelowTolerance⟩ positive_source_success
    premises norms boundary error_mem height_coercivity

theorem zero_strict_accuracy
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises zeroInput e edot D W)
    (norms : TraceKornPremises zeroInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises zeroInput W Tn height slope vTop)
    (error_mem : MemLp (heightError zeroInput height) 2 area)
    (height_coercivity : ratioValue zeroInput.«parameters».density * ratioValue zeroInput.«parameters».gravity *
      (∫ x, heightError zeroInput height x ^ 2 ∂area) ≤ e (ratioValue zeroInput.horizon)) :
    |observation (heightError zeroInput height)| < ratioValue zeroInput.tolerance := by
  exact strict_accuracy zero_values ⟨zeroInput, .BelowTolerance⟩ zero_source_success rfl
    premises norms boundary error_mem height_coercivity

theorem positive_strict_accuracy
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises positiveInput e edot D W)
    (norms : TraceKornPremises positiveInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises positiveInput W Tn height slope vTop)
    (error_mem : MemLp (heightError positiveInput height) 2 area)
    (height_coercivity : ratioValue positiveInput.«parameters».density * ratioValue positiveInput.«parameters».gravity *
      (∫ x, heightError positiveInput height x ^ 2 ∂area) ≤ e (ratioValue positiveInput.horizon)) :
    |observation (heightError positiveInput height)| < ratioValue positiveInput.tolerance := by
  exact strict_accuracy positive_values ⟨positiveInput, .BelowTolerance⟩ positive_source_success rfl
    premises norms boundary error_mem height_coercivity

/-- The published upward decimal is applied only after the exact checked bound.
The left side is the complete physical-area average on the centered unit disk. -/
theorem zero_published_height_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises zeroInput e edot D W)
    (norms : TraceKornPremises zeroInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises zeroInput W Tn height slope vTop)
    (error_mem : MemLp (heightError zeroInput height) 2 area)
    (height_coercivity : ratioValue zeroInput.«parameters».density * ratioValue zeroInput.«parameters».gravity *
      (∫ x, heightError zeroInput height x ^ 2 ∂area) ≤ e (ratioValue zeroInput.horizon)) :
    |Real.pi⁻¹ * ∫ x in disk, heightError zeroInput height x| ≤ (12184 : ℝ) / 1000000000 := by
  rw [← observation_eq_physical_average]
  exact (zero_height_bound premises norms boundary error_mem height_coercivity).trans zero_published_height

theorem positive_published_height_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises positiveInput e edot D W)
    (norms : TraceKornPremises positiveInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises positiveInput W Tn height slope vTop)
    (error_mem : MemLp (heightError positiveInput height) 2 area)
    (height_coercivity : ratioValue positiveInput.«parameters».density * ratioValue positiveInput.«parameters».gravity *
      (∫ x, heightError positiveInput height x ^ 2 ∂area) ≤ e (ratioValue positiveInput.horizon)) :
    |Real.pi⁻¹ * ∫ x in disk, heightError positiveInput height x| ≤ (13928 : ℝ) / 1000000000 := by
  rw [← observation_eq_physical_average]
  exact (positive_height_bound premises norms boundary error_mem height_coercivity).trans positive_published_height

end

end Navier.TractionCap.SignedNormalFootprint

/-- info: 'Navier.TractionCap.SignedNormalFootprint.heightError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.heightError

/-- info: 'Navier.TractionCap.SignedNormalFootprint.observation_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.observation_energy

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_strict_accuracy

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_strict_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_strict_accuracy

/-- info: 'Navier.TractionCap.SignedNormalFootprint.zero_published_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.zero_published_height_bound

/-- info: 'Navier.TractionCap.SignedNormalFootprint.positive_published_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalFootprint.positive_published_height_bound
