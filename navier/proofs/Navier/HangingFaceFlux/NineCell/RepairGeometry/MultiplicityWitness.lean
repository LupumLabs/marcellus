import Navier.HangingFaceFlux.NineCell.Octree

namespace Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry

/-- The interior level-two cube refined in the six-chart witness. -/
def interiorCube : Cube := ⟨2, 1, 1, 1⟩

/-- Its six same-level neighbors survive the refinement. -/
def interiorRefinement : List Cube := refine (uniform 2) interiorCube

/-- Every child of the interior cube belongs to six charts on this ring-balanced tiling. -/
theorem interiorRefinement_spec :
    interiorRefinement.length = 71 ∧ Tiles 3 interiorRefinement ∧
    RingBalanced 3 interiorRefinement ∧
    ∀ A ∈ interiorCube.children, multiplicity interiorRefinement A = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry
