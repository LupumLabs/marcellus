import Navier.HangingFaceFlux.Quadtree.ParentLoss
import Navier.HangingFaceFlux.Quadtree.Remesh

/-! Decided witnesses for the parent-loss form. One parent `(2,1,1)` with rings on one side, two
opposite sides, two adjacent sides and all four sides attains the ratios `63/31`, `31/15`,
`27/11` and `11/3` of the ledger to the parent change. The square checkerboard is in
`SquareCheckerboard`. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-- The level-two grid of the unit square with the squares of `R` refined. -/
def refinedGrid2 (R : List Cell) : List Cell :=
  ((List.range 4).flatMap fun i => (List.range 4).map fun j => (⟨2, i, j⟩ : Cell)).filter
    (· ∉ R) ++ R.flatMap Cell.children

/-- A ledger that is `c` times the parent changes gives the same factor for `coarsenField`. -/
theorem coarsenField_change_of_ledger {u : Field} {L Ps : List Cell} {R : List Ring}
    (hf : FreshParents L Ps) (hs : RingSurvives L Ps R) {c : ℚ}
    (h : jointChange u Ps R = c * (Ps.map (parentChange u)).sum) :
    energy L (onFresh Ps (coarsenField u Ps R)) u = c * (Ps.map (parentChange u)).sum := by
  rw [jointChange_eq_energy u hf hs, h]

/-! ## One parent -/

def singleParent : List Cell := [⟨2, 1, 1⟩]

def singleOneMesh : List Cell := refinedGrid2 [⟨2, 1, 1⟩, ⟨2, 0, 1⟩]

def singleOneRings : List Ring := [(⟨2, 1, 1⟩, .west, ⟨2, 0, 1⟩)]

/-- Fresh field: the children of `(2,1,1)` carry the half defects `sideVal 1 0 0 0` with circulation
coordinate `circStar`, the kept pairs carry the parent halves, and every other normal is zero. -/
def singleOneFresh : Field := table
  [((⟨3, 1, 2⟩, .east), -1),
   ((⟨3, 1, 3⟩, .east), 1),
   ((⟨3, 2, 2⟩, .west), -1),
   ((⟨3, 2, 2⟩, .east), -1 / 8),
   ((⟨3, 2, 2⟩, .north), -7 / 8),
   ((⟨3, 2, 3⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), 1 / 8),
   ((⟨3, 2, 3⟩, .south), -7 / 8),
   ((⟨3, 3, 2⟩, .west), -1 / 8),
   ((⟨3, 3, 2⟩, .north), -1 / 8),
   ((⟨3, 3, 3⟩, .west), 1 / 8),
   ((⟨3, 3, 3⟩, .south), -1 / 8)]

/-- The parent `(2,1,1)` with one ring, on the west side, with half defects `(1, 0, 0, 0)`, on a
balanced tiling with a balanced coarsened tiling and a strongly tied fresh field. The parent
satisfies `ParentTied`, its circulation coordinate is `circStar`, and the ledger is `63 / 31`
times the parent change. -/
theorem single_one_ratio :
    Tiles 3 singleOneMesh ∧ Balanced 3 singleOneMesh ∧
      Tiles 3 (coarsen singleOneMesh ⟨2, 1, 1⟩) ∧
      Balanced 3 (coarsen singleOneMesh ⟨2, 1, 1⟩) ∧
      Strong 3 singleOneMesh singleOneFresh ∧
      (∀ r ∈ singleOneRings, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents singleOneMesh singleParent ∧
      RingSurvives singleOneMesh singleParent singleOneRings ∧
      RingConsistent singleOneFresh singleParent singleOneRings ∧
      RingStructured singleParent singleOneRings ∧
      ParentTied singleOneFresh ⟨2, 1, 1⟩ ∧
      (∀ s, halfDefect singleOneFresh ⟨2, 1, 1⟩ s = sideVal 1 0 0 0 s) ∧
      circCoord singleOneFresh ⟨2, 1, 1⟩ =
        circStar (halfDefect singleOneFresh ⟨2, 1, 1⟩) ∧
      (singleParent.map (parentChange singleOneFresh)).sum = 31 / 1536 ∧
      jointChange singleOneFresh singleParent singleOneRings =
        63 / 31 * (singleParent.map (parentChange singleOneFresh)).sum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def singleOppositeMesh : List Cell := refinedGrid2 [⟨2, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 2, 1⟩]

def singleOppositeRings : List Ring :=
  [(⟨2, 1, 1⟩, .west, ⟨2, 0, 1⟩), (⟨2, 1, 1⟩, .east, ⟨2, 2, 1⟩)]

/-- Fresh field: the children of `(2,1,1)` carry the half defects `sideVal 1 1 0 0` with circulation
coordinate `circStar`, the kept pairs carry the parent halves, and every other normal is zero. -/
def singleOppositeFresh : Field := table
  [((⟨3, 1, 2⟩, .east), -1),
   ((⟨3, 1, 3⟩, .east), 1),
   ((⟨3, 2, 2⟩, .west), -1),
   ((⟨3, 2, 2⟩, .east), -1 / 4),
   ((⟨3, 2, 2⟩, .north), -3 / 4),
   ((⟨3, 2, 3⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), 1 / 4),
   ((⟨3, 2, 3⟩, .south), -3 / 4),
   ((⟨3, 3, 2⟩, .west), -1 / 4),
   ((⟨3, 3, 2⟩, .east), -1),
   ((⟨3, 3, 2⟩, .north), 3 / 4),
   ((⟨3, 3, 3⟩, .west), 1 / 4),
   ((⟨3, 3, 3⟩, .east), 1),
   ((⟨3, 3, 3⟩, .south), 3 / 4),
   ((⟨3, 4, 2⟩, .west), -1),
   ((⟨3, 4, 3⟩, .west), 1)]

/-- The parent `(2,1,1)` with rings on the west and east sides, with half defects `(1, 1, 0, 0)`, on
a balanced tiling with a balanced coarsened tiling and a strongly tied fresh field. The parent
satisfies `ParentTied`, its circulation coordinate is `circStar`, and the ledger is `31 / 15`
times the parent change. -/
theorem single_opposite_ratio :
    Tiles 3 singleOppositeMesh ∧ Balanced 3 singleOppositeMesh ∧
      Tiles 3 (coarsen singleOppositeMesh ⟨2, 1, 1⟩) ∧
      Balanced 3 (coarsen singleOppositeMesh ⟨2, 1, 1⟩) ∧
      Strong 3 singleOppositeMesh singleOppositeFresh ∧
      (∀ r ∈ singleOppositeRings, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents singleOppositeMesh singleParent ∧
      RingSurvives singleOppositeMesh singleParent singleOppositeRings ∧
      RingConsistent singleOppositeFresh singleParent singleOppositeRings ∧
      RingStructured singleParent singleOppositeRings ∧
      ParentTied singleOppositeFresh ⟨2, 1, 1⟩ ∧
      (∀ s, halfDefect singleOppositeFresh ⟨2, 1, 1⟩ s = sideVal 1 1 0 0 s) ∧
      circCoord singleOppositeFresh ⟨2, 1, 1⟩ =
        circStar (halfDefect singleOppositeFresh ⟨2, 1, 1⟩) ∧
      (singleParent.map (parentChange singleOppositeFresh)).sum = 5 / 128 ∧
      jointChange singleOppositeFresh singleParent singleOppositeRings =
        31 / 15 * (singleParent.map (parentChange singleOppositeFresh)).sum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def singleAdjacentMesh : List Cell := refinedGrid2 [⟨2, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, 0⟩]

def singleAdjacentRings : List Ring :=
  [(⟨2, 1, 1⟩, .west, ⟨2, 0, 1⟩), (⟨2, 1, 1⟩, .south, ⟨2, 1, 0⟩)]

/-- Fresh field: the children of `(2,1,1)` carry the half defects `sideVal 1 0 (-1) 0` with
circulation coordinate `circStar`, the kept pairs carry the parent halves, and every other
normal is zero. -/
def singleAdjacentFresh : Field := table
  [((⟨3, 1, 2⟩, .east), -1),
   ((⟨3, 1, 3⟩, .east), 1),
   ((⟨3, 2, 1⟩, .north), 1),
   ((⟨3, 2, 2⟩, .west), -1),
   ((⟨3, 2, 2⟩, .east), 3 / 4),
   ((⟨3, 2, 2⟩, .south), 1),
   ((⟨3, 2, 2⟩, .north), -3 / 4),
   ((⟨3, 2, 3⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), 1 / 4),
   ((⟨3, 2, 3⟩, .south), -3 / 4),
   ((⟨3, 3, 1⟩, .north), -1),
   ((⟨3, 3, 2⟩, .west), 3 / 4),
   ((⟨3, 3, 2⟩, .south), -1),
   ((⟨3, 3, 2⟩, .north), -1 / 4),
   ((⟨3, 3, 3⟩, .west), 1 / 4),
   ((⟨3, 3, 3⟩, .south), -1 / 4)]

/-- The parent `(2,1,1)` with rings on the west and south sides, with half defects `(1, 0, -1, 0)`,
on a balanced tiling with a balanced coarsened tiling and a strongly tied fresh field. The
parent satisfies `ParentTied`, its circulation coordinate is `circStar`, and the ledger is `27 /
11` times the parent change. -/
theorem single_adjacent_ratio :
    Tiles 3 singleAdjacentMesh ∧ Balanced 3 singleAdjacentMesh ∧
      Tiles 3 (coarsen singleAdjacentMesh ⟨2, 1, 1⟩) ∧
      Balanced 3 (coarsen singleAdjacentMesh ⟨2, 1, 1⟩) ∧
      Strong 3 singleAdjacentMesh singleAdjacentFresh ∧
      (∀ r ∈ singleAdjacentRings, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents singleAdjacentMesh singleParent ∧
      RingSurvives singleAdjacentMesh singleParent singleAdjacentRings ∧
      RingConsistent singleAdjacentFresh singleParent singleAdjacentRings ∧
      RingStructured singleParent singleAdjacentRings ∧
      ParentTied singleAdjacentFresh ⟨2, 1, 1⟩ ∧
      (∀ s, halfDefect singleAdjacentFresh ⟨2, 1, 1⟩ s = sideVal 1 0 (-1) 0 s) ∧
      circCoord singleAdjacentFresh ⟨2, 1, 1⟩ =
        circStar (halfDefect singleAdjacentFresh ⟨2, 1, 1⟩) ∧
      (singleParent.map (parentChange singleAdjacentFresh)).sum = 11 / 384 ∧
      jointChange singleAdjacentFresh singleParent singleAdjacentRings =
        27 / 11 * (singleParent.map (parentChange singleAdjacentFresh)).sum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def singleFourMesh : List Cell :=
  refinedGrid2 [⟨2, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 2, 1⟩, ⟨2, 1, 0⟩, ⟨2, 1, 2⟩]

def singleFourRings : List Ring :=
  [(⟨2, 1, 1⟩, .west, ⟨2, 0, 1⟩), (⟨2, 1, 1⟩, .east, ⟨2, 2, 1⟩),
   (⟨2, 1, 1⟩, .south, ⟨2, 1, 0⟩), (⟨2, 1, 1⟩, .north, ⟨2, 1, 2⟩)]

/-- Fresh field: the children of `(2,1,1)` carry the half defects `sideVal 1 1 (-1) (-1)` with
circulation coordinate `circStar`, the kept pairs carry the parent halves, and every other
normal is zero. -/
def singleFourFresh : Field := table
  [((⟨3, 1, 2⟩, .east), -1),
   ((⟨3, 1, 3⟩, .east), 1),
   ((⟨3, 2, 1⟩, .north), 1),
   ((⟨3, 2, 2⟩, .west), -1),
   ((⟨3, 2, 2⟩, .east), 1 / 2),
   ((⟨3, 2, 2⟩, .south), 1),
   ((⟨3, 2, 2⟩, .north), -1 / 2),
   ((⟨3, 2, 3⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), -1 / 2),
   ((⟨3, 2, 3⟩, .south), -1 / 2),
   ((⟨3, 2, 3⟩, .north), 1),
   ((⟨3, 2, 4⟩, .south), 1),
   ((⟨3, 3, 1⟩, .north), -1),
   ((⟨3, 3, 2⟩, .west), 1 / 2),
   ((⟨3, 3, 2⟩, .east), -1),
   ((⟨3, 3, 2⟩, .south), -1),
   ((⟨3, 3, 2⟩, .north), 1 / 2),
   ((⟨3, 3, 3⟩, .west), -1 / 2),
   ((⟨3, 3, 3⟩, .east), 1),
   ((⟨3, 3, 3⟩, .south), 1 / 2),
   ((⟨3, 3, 3⟩, .north), -1),
   ((⟨3, 3, 4⟩, .south), -1),
   ((⟨3, 4, 2⟩, .west), -1),
   ((⟨3, 4, 3⟩, .west), 1)]

/-- The parent `(2,1,1)` with rings on all four sides, with half defects `(1, 1, -1, -1)`, on a
balanced tiling with a balanced coarsened tiling and a strongly tied fresh field. The parent
satisfies `ParentTied`, its circulation coordinate is `circStar`, and the ledger is `11 / 3`
times the parent change. -/
theorem single_four_ratio :
    Tiles 3 singleFourMesh ∧ Balanced 3 singleFourMesh ∧
      Tiles 3 (coarsen singleFourMesh ⟨2, 1, 1⟩) ∧
      Balanced 3 (coarsen singleFourMesh ⟨2, 1, 1⟩) ∧
      Strong 3 singleFourMesh singleFourFresh ∧
      (∀ r ∈ singleFourRings, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents singleFourMesh singleParent ∧
      RingSurvives singleFourMesh singleParent singleFourRings ∧
      RingConsistent singleFourFresh singleParent singleFourRings ∧
      RingStructured singleParent singleFourRings ∧
      ParentTied singleFourFresh ⟨2, 1, 1⟩ ∧
      (∀ s, halfDefect singleFourFresh ⟨2, 1, 1⟩ s = sideVal 1 1 (-1) (-1) s) ∧
      circCoord singleFourFresh ⟨2, 1, 1⟩ =
        circStar (halfDefect singleFourFresh ⟨2, 1, 1⟩) ∧
      (singleParent.map (parentChange singleFourFresh)).sum = 1 / 32 ∧
      jointChange singleFourFresh singleParent singleFourRings =
        11 / 3 * (singleParent.map (parentChange singleFourFresh)).sum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.Quadtree
