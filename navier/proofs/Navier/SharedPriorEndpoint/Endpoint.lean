import Mathlib.Tactic.Ring
import Navier.PersistentConditioning.Continuation

/-! A dual bounds the signed row on the original law. A feasible prior with
positive report mass checks the endpoint gap in the same units as the query. -/

namespace Navier.SharedPriorEndpoint

open scoped BigOperators
open Navier.PersistentConditioning.Continuation.Weights (readout readout_apply)

inductive ConstraintSense where
  | atMost
  | equal
  deriving DecidableEq

structure Constraint (Atom : Type*) where
  coefficients : Atom → ℚ
  rhs : ℚ
  sense : ConstraintSense

variable {Atom Row : Type*}

def Constraint.admitsPrice (c : Constraint Atom) (p : ℚ) : Prop :=
  match c.sense with
  | .atMost => 0 ≤ p
  | .equal => True

variable [Fintype Atom]

def Constraint.holds (c : Constraint Atom) (w : Atom → ℚ) : Prop :=
  match c.sense with
  | .atMost => readout c.coefficients w ≤ c.rhs
  | .equal => readout c.coefficients w = c.rhs

theorem Constraint.priced_le (c : Constraint Atom) {w : Atom → ℚ} {p : ℚ}
    (price : c.admitsPrice p) (sat : c.holds w) :
    p * readout c.coefficients w ≤ p * c.rhs := by
  cases h : c.sense with
  | atMost =>
      exact mul_le_mul_of_nonneg_left (by simpa [holds, h] using sat)
        (by simpa [admitsPrice, h] using price)
  | equal => rw [show readout c.coefficients w = c.rhs by simpa [holds, h] using sat]

structure Feasible (law : Row → Constraint Atom) (w : Atom → ℚ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  normalized : ∑ a, w a = 1
  holds : ∀ i, (law i).holds w

/-- Normalization has a free price. A signed price for an original row is
admitted only if that row is an equality. -/
structure Dual (law : Row → Constraint Atom) where
  normalization : ℚ
  price : Row → ℚ
  admitted : ∀ i, (law i).admitsPrice (price i)

def Dual.coefficient [Fintype Row] {law : Row → Constraint Atom} (d : Dual law) (a : Atom) : ℚ :=
  d.normalization + ∑ i, d.price i * (law i).coefficients a

def Dual.cost [Fintype Row] {law : Row → Constraint Atom} (d : Dual law) : ℚ :=
  d.normalization + ∑ i, d.price i * (law i).rhs

private theorem readout_mono {w lower upper : Atom → ℚ} (nonneg : ∀ a, 0 ≤ w a)
    (ordered : ∀ a, lower a ≤ upper a) : readout lower w ≤ readout upper w := by
  simp only [readout_apply]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ordered a) (nonneg a)

theorem Dual.readout_le_cost [Fintype Row] {law : Row → Constraint Atom} (d : Dual law)
    {w objective : Atom → ℚ} (feasible : Feasible law w)
    (dominates : ∀ a, objective a ≤ d.coefficient a) : readout objective w ≤ d.cost := by
  apply (readout_mono feasible.nonneg dominates).trans
  have expand : readout d.coefficient w =
      d.normalization + ∑ i, d.price i * readout (law i).coefficients w := by
    simp only [readout_apply, coefficient, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_mul, feasible.normalized, mul_one]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [expand, cost]
  exact add_le_add (le_refl _) (Finset.sum_le_sum fun i _ =>
    (law i).priced_le (d.admitted i) (feasible.holds i))

inductive Direction where
  | upper
  | lower
  deriving DecidableEq

def Direction.slack : Direction → ℚ → ℚ → ℚ
  | .upper, endpoint, value => endpoint - value
  | .lower, endpoint, value => value - endpoint

def Direction.outward : Direction → ℚ → ℚ → ℚ
  | .upper, endpoint, repair => endpoint + repair
  | .lower, endpoint, repair => endpoint - repair

/-- The numerator is a subset of the exact report event, with carried hits included. -/
@[ext] structure Regions (Atom : Type*) where
  report : Set Atom
  hit : Set Atom
  hitSubset : hit ⊆ report

noncomputable def indicator (event : Set Atom) (a : Atom) : ℚ := by
  classical
  exact if a ∈ event then 1 else 0

namespace Regions

variable (r : Regions Atom)

noncomputable def reportMass (w : Atom → ℚ) : ℚ := readout (indicator r.report) w

noncomputable def hitMass (w : Atom → ℚ) : ℚ := readout (indicator r.hit) w

theorem reportMass_nonneg {w : Atom → ℚ} (nonneg : ∀ a, 0 ≤ w a) : 0 ≤ r.reportMass w := by
  classical
  exact Finset.sum_nonneg fun a _ => mul_nonneg (by simp [indicator]; split <;> norm_num)
    (nonneg a)

theorem hitMass_le_reportMass {w : Atom → ℚ} (nonneg : ∀ a, 0 ≤ w a) :
    r.hitMass w ≤ r.reportMass w := by
  classical
  apply readout_mono nonneg
  intro a
  by_cases h : a ∈ r.hit
  · simp [indicator, h, r.hitSubset h]
  · by_cases hReport : a ∈ r.report <;> simp [indicator, h, hReport]

/-- Root queries use the entire inventory as the report event. -/
def root (hit : Set Atom) : Regions Atom := ⟨Set.univ, hit, Set.subset_univ _⟩

@[simp] theorem root_reportMass (hit : Set Atom) {w : Atom → ℚ} (normalized : ∑ a, w a = 1) :
    (root hit).reportMass w = 1 := by
  classical
  simp [root, reportMass, readout_apply, indicator, normalized]

/-- The oriented conditional objective, whose required upper bound is zero. -/
noncomputable def signedRow (direction : Direction) (endpoint : ℚ) (a : Atom) : ℚ :=
  match direction with
  | .upper => indicator r.hit a - endpoint * indicator r.report a
  | .lower => endpoint * indicator r.report a - indicator r.hit a

omit [Fintype Atom] in
theorem signedRow_outward (direction : Direction) (endpoint repair : ℚ) (a : Atom) :
    r.signedRow direction (direction.outward endpoint repair) a =
      r.signedRow direction endpoint a - repair * indicator r.report a := by
  cases direction <;> simp [signedRow, Direction.outward] <;> ring

theorem slack_mul_eq {w : Atom → ℚ} {direction : Direction} {endpoint : ℚ}
    (positive : 0 < r.reportMass w) :
    direction.slack endpoint (r.hitMass w / r.reportMass w) * r.reportMass w =
      -readout (r.signedRow direction endpoint) w := by
  have cancel := div_mul_cancel₀ (r.hitMass w) positive.ne'
  cases direction <;>
    simp only [Direction.slack, signedRow, readout_apply, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum] <;>
    rw [cancel] <;> simp only [hitMass, reportMass, readout_apply] <;> ring

end Regions

/-- Proved for the selected original law and direction. Exact endpoints use zero gap. -/
structure EndpointAssessment (law : Row → Constraint Atom) (r : Regions Atom)
    (direction : Direction) (endpoint tolerance : ℚ) : Prop where
  universal : ∀ w, Feasible law w → 0 < r.reportMass w →
    0 ≤ direction.slack endpoint (r.hitMass w / r.reportMass w)
  witness : ∃ w, Feasible law w ∧ 0 < r.reportMass w ∧
    direction.slack endpoint (r.hitMass w / r.reportMass w) ≤ tolerance

theorem EndpointAssessment.possible {law : Row → Constraint Atom} {r : Regions Atom}
    {direction : Direction} {endpoint tolerance : ℚ}
    (certified : EndpointAssessment law r direction endpoint tolerance) :
    ∃ w, Feasible law w ∧ 0 < r.reportMass w := by
  obtain ⟨w, feasible, positive, _⟩ := certified.witness
  exact ⟨w, feasible, positive⟩

variable [Fintype Row]

/-- Both gap comparisons use the same signed row and the witness's exact mass. -/
theorem Dual.assess {law : Row → Constraint Atom} (d : Dual law) {r : Regions Atom}
    {direction : Direction} {endpoint tolerance : ℚ} {w : Atom → ℚ}
    (dominates : ∀ a, r.signedRow direction endpoint a ≤ d.coefficient a)
    (cost : d.cost ≤ 0) (feasible : Feasible law w) (positive : 0 < r.reportMass w)
    (gap : -readout (r.signedRow direction endpoint) w ≤ tolerance * r.reportMass w) :
    EndpointAssessment law r direction endpoint tolerance := by
  constructor
  · intro v feasibleV positiveV
    have bound := (d.readout_le_cost feasibleV dominates).trans cost
    have slack := (r.slack_mul_eq positiveV).trans_ge (neg_nonneg.mpr bound)
    exact nonneg_of_mul_nonneg_left slack positiveV
  · refine ⟨w, feasible, positive, (mul_le_mul_iff_left₀ positive).mp ?_⟩
    rwa [r.slack_mul_eq positive]

/-- A coefficient repair supported on the report can move the endpoint outward
without imposing a uniform lower bound on positive report masses. -/
theorem Dual.assess_with_relative_repair {law : Row → Constraint Atom} (d : Dual law)
    {r : Regions Atom} {direction : Direction} {endpoint repair tolerance : ℚ} {w : Atom → ℚ}
    (dominates : ∀ a,
      r.signedRow direction endpoint a - repair * indicator r.report a ≤ d.coefficient a)
    (cost : d.cost ≤ 0) (feasible : Feasible law w) (positive : 0 < r.reportMass w)
    (gap : -readout (r.signedRow direction (direction.outward endpoint repair)) w ≤
      tolerance * r.reportMass w) :
    EndpointAssessment law r direction (direction.outward endpoint repair) tolerance :=
  d.assess (fun a => r.signedRow_outward direction endpoint repair a ▸ dominates a)
    cost feasible positive gap

/-- The feasible-law premise distinguishes an impossible report from an empty model. -/
theorem Dual.impossible_report {law : Row → Constraint Atom} (d : Dual law) {r : Regions Atom}
    (nonempty : ∃ w, Feasible law w) (dominates : ∀ a, indicator r.report a ≤ d.coefficient a)
    (cost : d.cost ≤ 0) :
    (∃ w, Feasible law w) ∧ ∀ w, Feasible law w → r.reportMass w = 0 := by
  refine ⟨nonempty, fun w feasible => ?_⟩
  exact le_antisymm ((d.readout_le_cost feasible dominates).trans cost)
    (r.reportMass_nonneg feasible.nonneg)

end Navier.SharedPriorEndpoint
