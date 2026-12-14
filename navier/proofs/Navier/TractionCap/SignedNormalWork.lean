import Navier.TractionCap.SignedNormalAnchors
import Navier.Semantics.TractionCapStationary

/-! The fixed nonlinear signed-normal cap bound to the two actual source inputs.

One centered projected-area measure is used for the cap, boundary work and top
trace. The supplied height, slope and top velocity still require independent
physical graph/trace interpretation. The stationary PDE balance, kinetic and
trace/Korn inequalities, scaled energy `e=2Z`, and initial comparison remain
explicit premises. Numeric success establishes none of those physical facts.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness Navier.TractionCap.Work
open Navier.TractionCap.SignedNormalAnchors
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapWork
open Navier.Semantics.TractionCapStationary Navier.Semantics.TractionCapStationaryMoments
open MeasureTheory Set

namespace Navier.TractionCap.SignedNormalWork

set_option autoImplicit false

noncomputable section

/-- The proved complete nonlinear cap has the value of the original source
word `29/200000`; its equivalent `145/10^6` encoding is not substituted. -/
theorem complete_cap {w : StationaryWitness} {y0 q radius height : ℝ}
    (values : Values w y0 q radius height) :
    (∫ x, capSquared maxSlope (restoring x - pressure x) (load x) ∂area) ≤
      ratioValue w.defect_cap ^ 2 := by
  calc
    _ ≤ defectCap ^ 2 := by
      simpa only [pressure, sub_zero] using signed_normal_complete_cap
    _ = ratioValue w.defect_cap ^ 2 := by
      rw [values.defect_cap]
      norm_num [defectCap]

/-- The exact fields used by the complete cap and work ledger. All spatial
integrals and norms use the same centered normalized projected area. -/
structure BoundaryPremises (w : StationaryWitness) (W Tn : ℝ → ℝ)
    (height : ℝ → Point → ℝ) (slope : ℝ → Point → Horizontal)
    (vTop : ℝ → Point → Cartesian) : Prop where
  admitted : ∀ t ∈ Ioo 0 (ratioValue w.horizon), ∀ᵐ x ∂area, ‖slope t x‖ ≤ maxSlope
  boundary_mem : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
    MemLp (fun x => stationaryBoundary (restoring x) (pressure x) (load x)
      (height t x) (slope t x)) 2 area
  top_mem : ∀ t ∈ Ioo 0 (ratioValue w.horizon), MemLp (vTop t) 2 area
  work_eq : ∀ t ∈ Ioo 0 (ratioValue w.horizon), W t =
    ∫ x, inner ℝ (stationaryBoundary (restoring x) (pressure x) (load x)
      (height t x) (slope t x)) (vTop t x) ∂area
  top_norm_eq : ∀ t, ∀ ht : t ∈ Ioo 0 (ratioValue w.horizon),
    Tn t = ‖(top_mem t ht).toLp (vTop t)‖

/-- The nonlinear complete cap supplies the work estimate rather than asking
the caller for the quartic inequality or its scalar forcing consequence. -/
theorem BoundaryPremises.work_bound
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    {W Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (boundary : BoundaryPremises w W Tn height slope vTop)
    (values : Values w y0 q radius heightUpper) :
    ∀ t ∈ Ioo 0 (ratioValue w.horizon), |W t| ≤ ratioValue w.defect_cap * Tn t := by
  intro t ht
  rw [boundary.work_eq t ht, boundary.top_norm_eq t ht]
  exact stationary_boundary_work_le maxSlope_pos.le (ratio_nonneg _)
    restoring pressure load (by simpa only [pressure, sub_zero] using cap_integrable)
    (complete_cap values) (height t) (slope t) (boundary.admitted t ht) (vTop t)
    (boundary.boundary_mem t ht) (boundary.top_mem t ht)

/-- Actual source acceptance, the complete cap and independent analytic ledger
derive the existing scalar evolution premises on the same checked interval. -/
theorem BoundaryPremises.toEvolutionPremises
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (boundary : BoundaryPremises w W Tn height slope vTop)
    (values : Values w y0 q radius heightUpper) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn) : EvolutionPremises w e edot := by
  exact premises.toEvolutionPremises_of_trace_korn out called norms (boundary.work_bound values)

private theorem radius_bound
    {w : StationaryWitness} {y0 q radius heightUpper : ℝ}
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (values : Values w y0 q radius heightUpper) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (boundary : BoundaryPremises w W Tn height slope vTop) :
    Real.sqrt (e (ratioValue w.horizon)) ≤ ratioValue out.witness.radius_upper := by
  exact checked_radius_bound_of_stationary_boundary w out called area maxSlope_pos.le
    restoring pressure load (by simpa only [pressure, sub_zero] using cap_integrable)
    (complete_cap values) height slope boundary.admitted vTop boundary.boundary_mem
    boundary.top_mem premises norms boundary.work_eq boundary.top_norm_eq

/-- The zero-initial anchor retains its energy-continuous initial-limit
convention; no classical initial compatibility follows from this conclusion. -/
theorem zero_radius_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises zeroInput e edot D W)
    (norms : TraceKornPremises zeroInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises zeroInput W Tn height slope vTop) :
    Real.sqrt (e (ratioValue zeroInput.horizon)) ≤ ratioValue zeroInput.radius_upper := by
  exact radius_bound zero_values ⟨zeroInput, .BelowTolerance⟩ zero_source_success premises norms boundary

/-- The positive initial budget is supplied for the same physical comparison. -/
theorem positive_radius_bound
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {height : ℝ → Point → ℝ}
    {slope : ℝ → Point → Horizontal} {vTop : ℝ → Point → Cartesian}
    (premises : WorkPremises positiveInput e edot D W)
    (norms : TraceKornPremises positiveInput e D V Vz Eps Tn)
    (boundary : BoundaryPremises positiveInput W Tn height slope vTop) :
    Real.sqrt (e (ratioValue positiveInput.horizon)) ≤ ratioValue positiveInput.radius_upper := by
  exact radius_bound positive_values ⟨positiveInput, .BelowTolerance⟩ positive_source_success
    premises norms boundary

end

end Navier.TractionCap.SignedNormalWork

/-- info: 'Navier.TractionCap.SignedNormalWork.complete_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.complete_cap

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.work_bound

/-- info: 'Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.BoundaryPremises.toEvolutionPremises

/-- info: 'Navier.TractionCap.SignedNormalWork.zero_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.zero_radius_bound

/-- info: 'Navier.TractionCap.SignedNormalWork.positive_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.SignedNormalWork.positive_radius_bound
