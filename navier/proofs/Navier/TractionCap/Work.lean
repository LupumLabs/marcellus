import Navier.TractionCap.Witness
import Navier.Semantics.TractionCapWork

/-! Source-derived stationary work comparison.

The squared radius `e` uses the convention `e = 2Z`. Its physical meaning,
the stationary signed energy balance, kinetic coercivity, trace and Korn
inequalities, graph interpretation and initial compatibility are independent
premises. Successful rational checking authenticates none of those premises.
All coefficients, the initial radius and the time interval come from the same
checked input. Differentiability and work estimates hold at every interior time.
-/

open Aeneas Aeneas.Std Result NavierTractionCapSource
open Navier.TractionCap.Numeric Navier.TractionCap.Witness
open Navier.Semantics.TractionCapBoundary Navier.Semantics.TractionCapWork
open MeasureTheory Set

namespace Navier.TractionCap.Work

set_option autoImplicit false

noncomputable section

/-- The stationary signed energy ledger for the already scaled energy `e=2Z`.
No forcing bound or boundary estimate is assumed here. -/
structure WorkPremises (w : StationaryWitness) (e edot D W : ℝ → ℝ) : Prop where
  continuous : ContinuousOn e (Icc 0 (ratioValue w.horizon))
  nonnegative : ∀ t ∈ Icc 0 (ratioValue w.horizon), 0 ≤ e t
  derivative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), HasDerivAt e (edot t) t
  balance : ∀ t ∈ Ioo 0 (ratioValue w.horizon), edot t / 2 + D t ≤ -W t
  initial : e 0 ≤ ratioValue w.initial_radius ^ 2

/-- Explicit norm estimates for the same density, viscosity, Korn constant,
energy and interval as the work ledger. The boundary work estimate is separate
so that the complete Cartesian cap can supply it with one explicit measure. -/
structure TraceKornPremises (w : StationaryWitness)
    (e D V Vz Eps Tn : ℝ → ℝ) : Prop where
  velocity_nonnegative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), 0 ≤ V t
  vertical_nonnegative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), 0 ≤ Vz t
  strain_nonnegative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), 0 ≤ Eps t
  top_nonnegative : ∀ t ∈ Ioo 0 (ratioValue w.horizon), 0 ≤ Tn t
  kinetic : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
    ratioValue w.«parameters».density * V t ^ 2 ≤ e t
  dissipation : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
    D t = 2 * ratioValue w.«parameters».viscosity * Eps t ^ 2
  trace : ∀ t ∈ Ioo 0 (ratioValue w.horizon), Tn t ^ 2 ≤ 2 * V t * Vz t
  korn : ∀ t ∈ Ioo 0 (ratioValue w.horizon), Vz t ≤ ratioValue w.korn * Eps t

/-- Trace, Korn, kinetic and work estimates derive the quartic inequality and
the existing scalar evolution interface. Only actual checker success supplies
the positive density and viscosity. -/
theorem WorkPremises.toEvolutionPremises_of_trace_korn
    {w : StationaryWitness} {e edot D W V Vz Eps Tn : ℝ → ℝ}
    (premises : WorkPremises w e edot D W) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
      |W t| ≤ ratioValue w.defect_cap * Tn t) : EvolutionPremises w e edot := by
  have polynomial : Polynomial w := (check_success w out called).2.2.2
  refine ⟨premises.continuous, premises.nonnegative, premises.derivative, ?_, premises.initial⟩
  intro t ht
  have dissipation_nonnegative : 0 ≤ D t := by
    rw [norms.dissipation t ht]
    exact mul_nonneg (mul_nonneg (by norm_num) polynomial.viscosity_pos.le) (sq_nonneg _)
  have quartic := work_fourth_of_trace_korn
    polynomial.density_pos polynomial.viscosity_pos
    polynomial.korn_nonneg polynomial.defect_cap_nonneg
    (norms.velocity_nonnegative t ht) (norms.vertical_nonnegative t ht)
    (norms.strain_nonnegative t ht) (norms.top_nonnegative t ht)
    (norms.kinetic t ht) (norms.dissipation t ht)
    (norms.trace t ht) (norms.korn t ht) (work t ht)
  exact stationary_forcing_of_work polynomial.density_pos polynomial.viscosity_pos
    (premises.nonnegative t (Ioo_subset_Icc_self ht)) dissipation_nonnegative
    (premises.balance t ht) quartic

/-- The checked radius follows from the signed work and explicit norm ledger. -/
theorem checked_radius_bound_of_trace_korn (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot D W V Vz Eps Tn : ℝ → ℝ} (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
      |W t| ≤ ratioValue w.defect_cap * Tn t) :
    Real.sqrt (e (ratioValue w.horizon)) ≤ ratioValue out.witness.radius_upper := by
  exact checked_radius_bound w out called
    (premises.toEvolutionPremises_of_trace_korn out called norms work)

/-- Observation energy remains an independent premise of the height bound. -/
theorem checked_height_bound_of_trace_korn (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {observation : ℝ}
    (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
      |W t| ≤ ratioValue w.defect_cap * Tn t)
    (observation_energy : observation ^ 2 * ratioValue w.«parameters».density *
      ratioValue w.«parameters».gravity ≤ ratioValue w.observation_norm_squared *
        e (ratioValue w.horizon)) :
    |observation| ≤ ratioValue out.witness.height_upper := by
  exact checked_height_bound w out called
    (premises.toEvolutionPremises_of_trace_korn out called norms work) observation_energy

/-- Strict accuracy additionally requires the actual returned strict decision. -/
theorem checked_strict_accuracy_of_trace_korn (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    (below : out.accuracy = .BelowTolerance)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} {observation : ℝ}
    (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
      |W t| ≤ ratioValue w.defect_cap * Tn t)
    (observation_energy : observation ^ 2 * ratioValue w.«parameters».density *
      ratioValue w.«parameters».gravity ≤ ratioValue w.observation_norm_squared *
        e (ratioValue w.horizon)) :
    |observation| < ratioValue out.witness.tolerance := by
  exact checked_strict_accuracy w out called below
    (premises.toEvolutionPremises_of_trace_korn out called norms work) observation_energy

/-- A complete stationary slope-ball cap supplies the work estimate on the
identical projected-area measure used by the top trace. Identifying the supplied
fields with the exact graph and velocity, and establishing the signed stationary
balance for this pressure reconstruction, remain independent premises. -/
theorem checked_radius_bound_of_stationary_boundary
    (w : StationaryWitness) (out : Checked)
    (called : free_surface.traction_cap.check_stationary w = ok (.Ok out))
    {X : Type*} [MeasurableSpace X] (projected : Measure X) {M : ℝ} (hM : 0 ≤ M)
    (restoring pressure : X → ℝ) (tau : X → Cartesian)
    (cap_integrable : Integrable
      (fun x => capSquared M (restoring x - pressure x) (tau x)) projected)
    (cap_bound : (∫ x, capSquared M (restoring x - pressure x) (tau x) ∂projected) ≤
      ratioValue w.defect_cap ^ 2)
    (height : ℝ → X → ℝ) (slope : ℝ → X → Horizontal)
    (admitted : ∀ t ∈ Ioo 0 (ratioValue w.horizon), ∀ᵐ x ∂projected, ‖slope t x‖ ≤ M)
    (vTop : ℝ → X → Cartesian)
    (boundary_mem : ∀ t ∈ Ioo 0 (ratioValue w.horizon),
      MemLp (fun x => stationaryBoundary (restoring x) (pressure x) (tau x)
        (height t x) (slope t x)) 2 projected)
    (top_mem : ∀ t ∈ Ioo 0 (ratioValue w.horizon), MemLp (vTop t) 2 projected)
    {e edot D W V Vz Eps Tn : ℝ → ℝ} (premises : WorkPremises w e edot D W)
    (norms : TraceKornPremises w e D V Vz Eps Tn)
    (work_eq : ∀ t ∈ Ioo 0 (ratioValue w.horizon), W t =
      ∫ x, inner ℝ (stationaryBoundary (restoring x) (pressure x) (tau x)
        (height t x) (slope t x)) (vTop t x) ∂projected)
    (top_norm_eq : ∀ t, ∀ ht : t ∈ Ioo 0 (ratioValue w.horizon),
      Tn t = ‖(top_mem t ht).toLp (vTop t)‖) :
    Real.sqrt (e (ratioValue w.horizon)) ≤ ratioValue out.witness.radius_upper := by
  apply checked_radius_bound_of_trace_korn w out called premises norms
  intro t ht
  rw [work_eq t ht, top_norm_eq t ht]
  exact stationary_boundary_work_le hM (ratio_nonneg _) restoring pressure tau
    cap_integrable cap_bound (height t) (slope t) (admitted t ht) (vTop t)
    (boundary_mem t ht) (top_mem t ht)

end

end Navier.TractionCap.Work

/-- info: 'Navier.TractionCap.Work.WorkPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.WorkPremises

/-- info: 'Navier.TractionCap.Work.TraceKornPremises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.TraceKornPremises

/-- info: 'Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.WorkPremises.toEvolutionPremises_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_radius_bound_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.checked_radius_bound_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_height_bound_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.checked_height_bound_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_strict_accuracy_of_trace_korn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.checked_strict_accuracy_of_trace_korn

/-- info: 'Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Work.checked_radius_bound_of_stationary_boundary
