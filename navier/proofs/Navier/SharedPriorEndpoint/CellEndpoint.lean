import Navier.SharedPriorEndpoint.Endpoint
import Navier.SharedPriorEndpoint.Projection

/-! Exact aggregation preserves both an endpoint bound and its witness when
the original law rows and the two query regions factor through the same cells. -/

namespace Navier.SharedPriorEndpoint

variable {Atom Cell Row : Type*}

def Constraint.pullback (c : Constraint Cell) (cellOf : Atom → Cell) : Constraint Atom :=
  ⟨c.coefficients ∘ cellOf, c.rhs, c.sense⟩

def Regions.pullback (r : Regions Cell) (cellOf : Atom → Cell) : Regions Atom :=
  ⟨cellOf ⁻¹' r.report, cellOf ⁻¹' r.hit, fun _ h => r.hitSubset h⟩

namespace Projection.Partition

variable [Fintype Atom] [Fintype Cell] (p : Partition Atom Cell)

theorem holds_pullback (c : Constraint Cell) (w : Atom → ℚ) :
    (c.pullback p.cellOf).holds w ↔ c.holds (p.aggregate w) := by
  unfold Constraint.holds Constraint.pullback
  rw [p.readout_aggregate]

theorem aggregate_feasible {law : Row → Constraint Cell} {w : Atom → ℚ}
    (feasible : SharedPriorEndpoint.Feasible (fun i => (law i).pullback p.cellOf) w) :
    SharedPriorEndpoint.Feasible law (p.aggregate w) :=
  ⟨p.aggregate_nonneg feasible.nonneg, (p.total_mass w).trans feasible.normalized,
    fun i => (p.holds_pullback (law i) w).mp (feasible.holds i)⟩

theorem lift_feasible {law : Row → Constraint Cell} {z : Cell → ℚ}
    (feasible : SharedPriorEndpoint.Feasible law z) :
    SharedPriorEndpoint.Feasible (fun i => (law i).pullback p.cellOf) (p.lift z) := by
  refine ⟨p.lift_nonneg feasible.nonneg, ?_, fun i => (p.holds_pullback _ _).mpr ?_⟩
  · rw [← p.total_mass (p.lift z), p.aggregate_lift, feasible.normalized]
  · rw [p.aggregate_lift]
    exact feasible.holds i

theorem reportMass_pullback (r : Regions Cell) (w : Atom → ℚ) :
    (r.pullback p.cellOf).reportMass w = r.reportMass (p.aggregate w) := by
  unfold Regions.reportMass
  apply p.readout_of_factor
  intro a
  rfl

theorem hitMass_pullback (r : Regions Cell) (w : Atom → ℚ) :
    (r.pullback p.cellOf).hitMass w = r.hitMass (p.aggregate w) := by
  unfold Regions.hitMass
  apply p.readout_of_factor
  intro a
  rfl

/-- Both directions use the same shared constraints, including their senses
and right-hand sides. The lift exhibits a feasible original witness. -/
theorem assessment_iff (law : Row → Constraint Cell) (r : Regions Cell)
    (direction : Direction) (endpoint tolerance : ℚ) :
    EndpointAssessment (fun i => (law i).pullback p.cellOf) (r.pullback p.cellOf)
      direction endpoint tolerance ↔ EndpointAssessment law r direction endpoint tolerance := by
  constructor
  · intro fine
    constructor
    · intro z feasible positive
      have mass : 0 < (r.pullback p.cellOf).reportMass (p.lift z) := by
        simpa only [p.reportMass_pullback, p.aggregate_lift] using positive
      simpa only [p.reportMass_pullback, p.hitMass_pullback, p.aggregate_lift] using
        fine.universal (p.lift z) (p.lift_feasible feasible) mass
    · obtain ⟨w, feasible, positive, within⟩ := fine.witness
      rw [p.reportMass_pullback] at positive
      rw [p.reportMass_pullback, p.hitMass_pullback] at within
      exact ⟨p.aggregate w, p.aggregate_feasible feasible, positive, within⟩
  · intro coarse
    constructor
    · intro w feasible positive
      rw [p.reportMass_pullback, p.hitMass_pullback]
      rw [p.reportMass_pullback] at positive
      exact coarse.universal (p.aggregate w) (p.aggregate_feasible feasible) positive
    · obtain ⟨z, feasible, positive, within⟩ := coarse.witness
      refine ⟨p.lift z, p.lift_feasible feasible, ?_, ?_⟩
      · simpa only [p.reportMass_pullback, p.aggregate_lift] using positive
      · simpa only [p.reportMass_pullback, p.hitMass_pullback, p.aggregate_lift] using within

end Projection.Partition

end Navier.SharedPriorEndpoint
