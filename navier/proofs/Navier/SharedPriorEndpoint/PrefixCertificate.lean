import Mathlib.Algebra.BigOperators.Fin
import Navier.SharedPriorEndpoint.Endpoint
import Navier.SharedPriorEndpoint.IntervalSweep
import Navier.SharedPriorEndpoint.Policy

/-! The signed residual is assembled from every priced source row and the two
policy regions. The sweep's success then bounds the actual prefix readout. -/

namespace Navier.SharedPriorEndpoint

open scoped BigOperators
open IntervalSweep (Term rowAt)
open Navier.PersistentConditioning.Continuation.Weights (readout)

structure IntervalConstraint (n : ℕ) where
  terms : List (Term n)
  rhs : ℚ
  sense : ConstraintSense

def IntervalConstraint.toConstraint {n : ℕ} (c : IntervalConstraint n) : Constraint (Fin n) :=
  ⟨rowAt c.terms, c.rhs, c.sense⟩

/-- Interval terms interpreting the exact report and joint-hit regions. -/
structure IntervalRegions {n : ℕ} (r : Regions (Fin n)) where
  report : List (Term n)
  hit : List (Term n)
  report_exact : ∀ a, rowAt report a = indicator r.report a
  hit_exact : ∀ a, rowAt hit a = indicator r.hit a

namespace IntervalRegions

variable {n m : ℕ} {r : Regions (Fin n)} (regions : IntervalRegions r)

def signedTerms (direction : Direction) (endpoint : ℚ) : List (Term n) :=
  match direction with
  | .upper => regions.hit ++ regions.report.map (Term.scale (-endpoint))
  | .lower => regions.report.map (Term.scale endpoint) ++ regions.hit.map (Term.scale (-1))

theorem rowAt_signedTerms (direction : Direction) (endpoint : ℚ) (a : Fin n) :
    rowAt (regions.signedTerms direction endpoint) a = r.signedRow direction endpoint a := by
  cases direction <;>
    simp [signedTerms, Regions.signedRow, regions.report_exact, regions.hit_exact, sub_eq_add_neg]

variable (input : Fin m → IntervalConstraint n)
variable (dual : Dual fun i => (input i).toConstraint)

/-- The check uses the issued prices, so changing a term changes the residual
being scanned. -/
def residualTerms (direction : Direction) (endpoint : ℚ) : List (Term n) :=
  Term.uniform n dual.normalization ::
    (List.ofFn fun i => (input i).terms.map (Term.scale (dual.price i))).flatten ++
    (regions.signedTerms direction endpoint).map (Term.scale (-1))

private theorem rowAt_flatten (rows : List (List (Term n))) (a : Fin n) :
    rowAt rows.flatten a = (rows.map fun terms => rowAt terms a).sum := by
  induction rows with
  | nil => simp
  | cons terms rows ih => simp [ih]

theorem rowAt_residualTerms (direction : Direction) (endpoint : ℚ) (a : Fin n) :
    rowAt (regions.residualTerms input dual direction endpoint) a =
      dual.coefficient a - r.signedRow direction endpoint a := by
  simp [residualTerms, rowAt_flatten, List.sum_ofFn, Function.comp_def, Dual.coefficient,
    IntervalConstraint.toConstraint, regions.rowAt_signedTerms, sub_eq_add_neg, add_assoc]

theorem assess {direction : Direction} {endpoint tolerance : ℚ} {w : Fin n → ℚ}
    (checked : IntervalSweep.check (regions.residualTerms input dual direction endpoint) = true)
    (cost : dual.cost ≤ 0) (feasible : Feasible (fun i => (input i).toConstraint) w)
    (positive : 0 < r.reportMass w)
    (gap : -readout (r.signedRow direction endpoint) w ≤ tolerance * r.reportMass w) :
    EndpointAssessment (fun i => (input i).toConstraint) r direction endpoint tolerance := by
  apply dual.assess _ cost feasible positive gap
  intro a
  have nonneg := (IntervalSweep.check_iff _).mp checked a
  rw [regions.rowAt_residualTerms input dual direction endpoint a] at nonneg
  exact sub_nonneg.mp nonneg

end IntervalRegions

namespace Policy.Prefix

variable {Atom Node Request : Type*} {Report : Request → Type*}
variable {controller : Controller Atom Node Request Report} {start finish : Node}

def certifiedRegions (p : Prefix controller start finish)
    (ranges : BackwardCertificate controller) : Regions Atom :=
  ⟨p.events.report, p.jointHitRegion ranges, p.jointHitRegion_subset_report ranges⟩

noncomputable def executionRegions (p : Prefix controller start finish) (horizon : ℕ) : Regions Atom where
  report := {a | (p.run horizon a).isSome = true}
  hit := {a | p.run horizon a = some true}
  hitSubset := by
    intro a h
    change p.run horizon a = some true at h
    simp [h]

theorem certifiedRegions_eq_execution (p : Prefix controller start finish)
    (ranges : BackwardCertificate controller) {horizon : ℕ}
    (fits : p.length ≤ horizon) (enough : controller.rank finish ≤ horizon - p.length)
    (initial : (Set.univ : Set Atom) ⊆ ranges.domain start) :
    p.certifiedRegions ranges = p.executionRegions horizon := by
  have coverage := p.report_subset_domain ranges initial
  apply Regions.ext
  · exact Set.ext fun a => (p.regions_eq_execution ranges fits enough coverage a).1
  · exact Set.ext fun a => (p.regions_eq_execution ranges fits enough coverage a).2

end Policy.Prefix

open Policy in
/-- A sweep and one feasible witness assess a conditional endpoint of the
ordered execution, including paid hits when the continuation is a stop. -/
theorem assess_ordered_prefix {n m horizon : ℕ} {Node Request : Type*}
    {Report : Request → Type*} {controller : Controller (Fin n) Node Request Report}
    {start finish : Node} (p : Prefix controller start finish)
    (ranges : BackwardCertificate controller)
    (fits : p.length ≤ horizon) (enough : controller.rank finish ≤ horizon - p.length)
    (initial : (Set.univ : Set (Fin n)) ⊆ ranges.domain start)
    (regions : IntervalRegions (p.certifiedRegions ranges))
    (input : Fin m → IntervalConstraint n) (dual : Dual fun i => (input i).toConstraint)
    {direction : Direction} {endpoint tolerance : ℚ} {w : Fin n → ℚ}
    (checked : IntervalSweep.check (regions.residualTerms input dual direction endpoint) = true)
    (cost : dual.cost ≤ 0) (feasible : Feasible (fun i => (input i).toConstraint) w)
    (positive : 0 < (p.certifiedRegions ranges).reportMass w)
    (gap : -readout ((p.certifiedRegions ranges).signedRow direction endpoint) w ≤
      tolerance * (p.certifiedRegions ranges).reportMass w) :
    EndpointAssessment (fun i => (input i).toConstraint) (p.executionRegions horizon)
      direction endpoint tolerance := by
  rw [← p.certifiedRegions_eq_execution ranges fits enough initial]
  exact regions.assess input dual checked cost feasible positive gap

end Navier.SharedPriorEndpoint
