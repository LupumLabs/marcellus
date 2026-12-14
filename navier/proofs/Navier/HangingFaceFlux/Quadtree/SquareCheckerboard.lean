import Navier.HangingFaceFlux.Quadtree.ParentLossCounterexamples
import Navier.HangingFaceFlux.Quadtree.RingCounterexamples

/-! The square checkerboard with rings to geometric neighbours (`Cell.across`): two diagonal
interior parents of the uniform level-three grid, ratio `4` of the ledger to the parent changes.
The change of `coarsenField` follows from the decided ledger by `jointChange_eq_energy`. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-! ## Square checkerboard with geometric rings -/

def squareParents4 : List Cell := [⟨2, 1, 1⟩, ⟨2, 2, 2⟩]

/-- Every side of both parents rings the geometric neighbour. -/
def squareRings4 : List Ring :=
  squareParents4.flatMap fun P =>
    allSides.filterMap fun s => (P.across s).map fun B => (P, s, B)

/-- Fresh field: the children of each parent carry the half defects `±(1, 1, -1, -1)` with
circulation coordinate `circStar`, the kept pairs carry the parent halves, and every other
normal is zero. -/
def squareFresh4 : Field := table
  [((⟨3, 1, 2⟩, .east), 1),
   ((⟨3, 1, 3⟩, .east), -1),
   ((⟨3, 2, 1⟩, .north), -1),
   ((⟨3, 2, 2⟩, .west), 1),
   ((⟨3, 2, 2⟩, .east), -1 / 2),
   ((⟨3, 2, 2⟩, .south), -1),
   ((⟨3, 2, 2⟩, .north), 1 / 2),
   ((⟨3, 2, 3⟩, .west), -1),
   ((⟨3, 2, 3⟩, .east), 1 / 2),
   ((⟨3, 2, 3⟩, .south), 1 / 2),
   ((⟨3, 2, 3⟩, .north), -1),
   ((⟨3, 2, 4⟩, .south), -1),
   ((⟨3, 3, 1⟩, .north), 1),
   ((⟨3, 3, 2⟩, .west), -1 / 2),
   ((⟨3, 3, 2⟩, .east), 1),
   ((⟨3, 3, 2⟩, .south), 1),
   ((⟨3, 3, 2⟩, .north), -1 / 2),
   ((⟨3, 3, 3⟩, .west), 1 / 2),
   ((⟨3, 3, 3⟩, .east), -1),
   ((⟨3, 3, 3⟩, .south), -1 / 2),
   ((⟨3, 3, 3⟩, .north), 1),
   ((⟨3, 3, 4⟩, .east), -1),
   ((⟨3, 3, 4⟩, .south), 1),
   ((⟨3, 3, 5⟩, .east), 1),
   ((⟨3, 4, 2⟩, .west), 1),
   ((⟨3, 4, 3⟩, .west), -1),
   ((⟨3, 4, 3⟩, .north), 1),
   ((⟨3, 4, 4⟩, .west), -1),
   ((⟨3, 4, 4⟩, .east), 1 / 2),
   ((⟨3, 4, 4⟩, .south), 1),
   ((⟨3, 4, 4⟩, .north), -1 / 2),
   ((⟨3, 4, 5⟩, .west), 1),
   ((⟨3, 4, 5⟩, .east), -1 / 2),
   ((⟨3, 4, 5⟩, .south), -1 / 2),
   ((⟨3, 4, 5⟩, .north), 1),
   ((⟨3, 4, 6⟩, .south), 1),
   ((⟨3, 5, 3⟩, .north), -1),
   ((⟨3, 5, 4⟩, .west), 1 / 2),
   ((⟨3, 5, 4⟩, .east), -1),
   ((⟨3, 5, 4⟩, .south), -1),
   ((⟨3, 5, 4⟩, .north), 1 / 2),
   ((⟨3, 5, 5⟩, .west), -1 / 2),
   ((⟨3, 5, 5⟩, .east), 1),
   ((⟨3, 5, 5⟩, .south), 1 / 2),
   ((⟨3, 5, 5⟩, .north), -1),
   ((⟨3, 5, 6⟩, .south), -1),
   ((⟨3, 6, 4⟩, .west), -1),
   ((⟨3, 6, 5⟩, .west), 1)]

/-- Five is not reached by this square checkerboard. On the uniform level-three grid two diagonal
interior parents carry eight geometric rings into six distinct kept squares, two of which
receive a ring from each parent. The fresh and coarsened lists are balanced tilings (the fresh
ones from `joint_changeSq_five_attained`) and the fresh field is strongly tied. Both parents
satisfy `ParentTied`; the parent changes sum to `1/16` and the ledger is `4` times that. -/
theorem square_checker_four :
    Tiles 3 checkerMesh ∧ Balanced 3 checkerMesh ∧
      Tiles 3 (squareParents4.foldl coarsen checkerMesh) ∧
      Balanced 3 (squareParents4.foldl coarsen checkerMesh) ∧
      Strong 3 checkerMesh squareFresh4 ∧ squareRings4.length = 8 ∧
      (∀ r ∈ squareRings4, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents checkerMesh squareParents4 ∧
      RingSurvives checkerMesh squareParents4 squareRings4 ∧
      RingConsistent squareFresh4 squareParents4 squareRings4 ∧
      RingStructured squareParents4 squareRings4 ∧
      (∀ P ∈ squareParents4, ParentTied squareFresh4 P) ∧
      (squareParents4.map (parentChange squareFresh4)).sum = 1 / 16 ∧
      jointChange squareFresh4 squareParents4 squareRings4 =
        4 * (squareParents4.map (parentChange squareFresh4)).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, t, b, -⟩ := joint_changeSq_five_attained
  refine ⟨t, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The change from the fresh field to `coarsenField` on the square checkerboard is `4` times the
parent changes, by `jointChange_eq_energy`. -/
theorem square_checker_four_change :
    energy checkerMesh
        (onFresh squareParents4 (coarsenField squareFresh4 squareParents4 squareRings4))
        squareFresh4 = 4 * (squareParents4.map (parentChange squareFresh4)).sum := by
  obtain ⟨-, -, -, -, -, -, -, hf, hs, -, -, -, -, h⟩ := square_checker_four
  exact coarsenField_change_of_ledger hf hs h

end Navier.HangingFaceFlux.Quadtree
