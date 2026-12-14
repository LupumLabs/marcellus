import Navier.GroundedPotential.Voxel

/-! The two-cell straight tunnel exercises both boundary laws and the shared axial edge. -/

namespace Navier.GroundedPotential.Controls

def straight : Certificate where
  size := ⟨2, 1, 1⟩
  denominator := 2
  entry p := if p.x = 0 then some (3, 1) else some (1, 0)

private theorem straight_covered : straight.Covered :=
  straight.covered_of_check_box (by decide +kernel)

theorem straight_unique : ∃! u : straight.mask.Active → ℝ, straight.mask.graph.Solution u :=
  ⟨straight.potential, straight.solution straight_covered (by decide), fun _ candidate =>
    straight.mask.graph.unique (straight.outlet_reachable straight_covered) candidate
      (straight.solution straight_covered (by decide))⟩

def inlet : straight.mask.Active := ⟨⟨0, 0, 0⟩, by decide⟩

def outlet : straight.mask.Active := ⟨⟨1, 0, 0⟩, by decide⟩

theorem straight_rates :
    straight.outward inlet .xMin = -1 ∧ straight.outward inlet .xMax = 1 ∧
    straight.outward outlet .xMin = -1 ∧ straight.outward outlet .xMax = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using straight.outward_eq (by decide) inlet .xMin (-1) 1 (by decide) (by decide)
  · simpa using straight.outward_eq (by decide) inlet .xMax 1 1 (by decide) (by decide)
  · simpa using straight.outward_eq (by decide) outlet .xMin (-1) 1 (by decide) (by decide)
  · simpa using straight.outward_eq (by decide) outlet .xMax 1 1 (by decide) (by decide)

end Navier.GroundedPotential.Controls
