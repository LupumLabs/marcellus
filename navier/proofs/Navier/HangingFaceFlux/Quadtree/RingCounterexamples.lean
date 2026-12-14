import Navier.HangingFaceFlux.Quadtree.RingComposition
import Navier.HangingFaceFlux.Quadtree.Counterexamples

/-! Exact witnesses and a control for simultaneous one-ring coarsening. Finite facts are closed by
kernel evaluation; the changes of `coarsenField` on the two witnesses follow from the decided
ledgers by `jointChange_eq_energy`. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-! ## H8 and H8* witnesses -/

/-- Fresh mesh: level two with both parents and their four kept neighbours refined. -/
def diagonalFreshMesh : List Cell :=
  ((List.range 4).flatMap fun i => (List.range 4).map fun j => (⟨2, i, j⟩ : Cell)).filter
    (fun c => c ∉ [⟨2, 1, 1⟩, ⟨2, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 2, 1⟩, ⟨2, 1, 0⟩, ⟨2, 1, 2⟩]) ++
    [⟨2, 1, 1⟩, ⟨2, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 2, 1⟩, ⟨2, 1, 0⟩, ⟨2, 1, 2⟩].flatMap Cell.children

def diagonalParents : List Cell := [⟨2, 1, 1⟩, ⟨2, 2, 2⟩]

/-- Four rings of the first parent and the west and south rings of the diagonal parent. -/
def diagonalRings : List Ring :=
  [(⟨2, 1, 1⟩, .west, ⟨2, 0, 1⟩), (⟨2, 1, 1⟩, .east, ⟨2, 2, 1⟩), (⟨2, 1, 1⟩, .south, ⟨2, 1, 0⟩),
   (⟨2, 1, 1⟩, .north, ⟨2, 1, 2⟩), (⟨2, 2, 2⟩, .west, ⟨2, 1, 2⟩), (⟨2, 2, 2⟩, .south, ⟨2, 2, 1⟩)]

/-- `ringAmp` values `(-1, -1, 1, 1)` on the first parent and `(1/4, -1/4)` on the second. -/
def diagonalFresh : Field := table
  [((⟨3, 1, 2⟩, .east), 1),
   ((⟨3, 1, 3⟩, .east), -1),
   ((⟨3, 2, 1⟩, .north), -1),
   ((⟨3, 2, 2⟩, .east), -1 / 2),
   ((⟨3, 2, 2⟩, .north), 1 / 2),
   ((⟨3, 2, 2⟩, .south), -1),
   ((⟨3, 2, 2⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), 1 / 2),
   ((⟨3, 2, 3⟩, .north), -1),
   ((⟨3, 2, 3⟩, .south), 1 / 2),
   ((⟨3, 2, 3⟩, .west), -1),
   ((⟨3, 2, 4⟩, .south), -1),
   ((⟨3, 3, 1⟩, .north), 1),
   ((⟨3, 3, 2⟩, .east), 1),
   ((⟨3, 3, 2⟩, .north), -1 / 2),
   ((⟨3, 3, 2⟩, .south), 1),
   ((⟨3, 3, 2⟩, .west), -1 / 2),
   ((⟨3, 3, 3⟩, .east), -1),
   ((⟨3, 3, 3⟩, .north), 1),
   ((⟨3, 3, 3⟩, .south), -1 / 2),
   ((⟨3, 3, 3⟩, .west), 1 / 2),
   ((⟨3, 3, 4⟩, .east), -1 / 4),
   ((⟨3, 3, 4⟩, .south), 1),
   ((⟨3, 3, 5⟩, .east), 1 / 4),
   ((⟨3, 4, 2⟩, .west), 1),
   ((⟨3, 4, 3⟩, .north), 1 / 4),
   ((⟨3, 4, 3⟩, .west), -1),
   ((⟨3, 4, 4⟩, .east), 3 / 16),
   ((⟨3, 4, 4⟩, .north), -3 / 16),
   ((⟨3, 4, 4⟩, .south), 1 / 4),
   ((⟨3, 4, 4⟩, .west), -1 / 4),
   ((⟨3, 4, 5⟩, .east), 1 / 16),
   ((⟨3, 4, 5⟩, .south), -3 / 16),
   ((⟨3, 4, 5⟩, .west), 1 / 4),
   ((⟨3, 5, 3⟩, .north), -1 / 4),
   ((⟨3, 5, 4⟩, .north), -1 / 16),
   ((⟨3, 5, 4⟩, .south), -1 / 4),
   ((⟨3, 5, 4⟩, .west), 3 / 16),
   ((⟨3, 5, 5⟩, .south), -1 / 16),
   ((⟨3, 5, 5⟩, .west), 1 / 16)]


/-- Kills: the single-ring constant `11/3` of `FreshRing.changeSq_le` bounds simultaneous
coarsening. Two diagonal parents share the kept square `(2,1,2)`; the fresh and coarsened lists
are balanced tilings, every ring joins a parent to the square across, and the ledger
`jointChange` is `109/29` times the parent changes. -/
theorem joint_changeSq_gt_eleven_thirds :
    Tiles 3 diagonalFreshMesh ∧ Balanced 3 diagonalFreshMesh ∧
      Strong 3 diagonalFreshMesh diagonalFresh ∧
      RingConsistent diagonalFresh diagonalParents diagonalRings ∧
      RingStructured diagonalParents diagonalRings ∧ (ringKept diagonalRings).length = 10 ∧
      (∀ r ∈ diagonalRings, r.1.across r.2.1 = some r.2.2) ∧
      Balanced 3 (coarsen (coarsen diagonalFreshMesh ⟨2, 1, 1⟩) ⟨2, 2, 2⟩) ∧
      (diagonalParents.map (parentChange diagonalFresh)).sum = 203 / 6144 ∧
      jointChange diagonalFresh diagonalParents diagonalRings = 763 / 6144 ∧
      (763 / 6144 : ℚ) = 109 / 29 * (203 / 6144) ∧ (11 / 3 : ℚ) < 109 / 29 ∧
      Tiles 3 (coarsen (coarsen diagonalFreshMesh ⟨2, 1, 1⟩) ⟨2, 2, 2⟩) ∧
      diagonalRings.map (ringAmp diagonalFresh) = [-1, -1, 1, 1, 1 / 4, -1 / 4] ∧
      FreshParents diagonalFreshMesh diagonalParents ∧
      RingSurvives diagonalFreshMesh diagonalParents diagonalRings := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The diagonal witness for the coarsened field: every kept cell survives, and the squared
change from the fresh field to `coarsenField` is `109/29` times the parent changes. Obtained by
`jointChange_eq_energy` from `joint_changeSq_gt_eleven_thirds`, not by evaluation. -/
theorem coarsenField_change_gt_eleven_thirds :
    energy diagonalFreshMesh
        (onFresh diagonalParents (coarsenField diagonalFresh diagonalParents diagonalRings))
        diagonalFresh = 109 / 29 * (diagonalParents.map (parentChange diagonalFresh)).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, hp, hj, he, -, -, -, hf, hs⟩ := joint_changeSq_gt_eleven_thirds
  rw [jointChange_eq_energy _ hf hs, hj, hp, he]

/-- Neighbouring square on the `n × n` torus of the same level. -/
def torusAcross (n : ℕ) (P : Cell) : Side → Cell
  | .west => ⟨P.l, (P.i + n - 1) % n, P.j⟩
  | .east => ⟨P.l, (P.i + 1) % n, P.j⟩
  | .south => ⟨P.l, P.i, (P.j + n - 1) % n⟩
  | .north => ⟨P.l, P.i, (P.j + 1) % n⟩

/-- Black squares of the level-two checkerboard on the torus. -/
def checkerParents : List Cell :=
  ((List.range 4).flatMap fun i => (List.range 4).map fun j => (⟨2, i, j⟩ : Cell)).filter
    fun c => (c.i + c.j) % 2 = 0

/-- Four rings per parent, to its torus neighbours. -/
def checkerRings : List Ring :=
  checkerParents.flatMap fun P => allSides.map fun s => (P, s, torusAcross 4 P s)

/-- The fresh mesh: the uniform level-three grid. -/
def checkerMesh : List Cell :=
  (List.range 8).flatMap fun i => (List.range 8).map fun j => (⟨3, i, j⟩ : Cell)

def checkerFresh : Field := table
  [((⟨3, 0, 0⟩, .east), 1 / 2),
   ((⟨3, 0, 0⟩, .north), -1 / 2),
   ((⟨3, 0, 0⟩, .south), 1),
   ((⟨3, 0, 0⟩, .west), -1),
   ((⟨3, 0, 1⟩, .east), -1 / 2),
   ((⟨3, 0, 1⟩, .north), 1),
   ((⟨3, 0, 1⟩, .south), -1 / 2),
   ((⟨3, 0, 1⟩, .west), 1),
   ((⟨3, 0, 2⟩, .south), 1),
   ((⟨3, 0, 2⟩, .west), 1),
   ((⟨3, 0, 3⟩, .north), 1),
   ((⟨3, 0, 3⟩, .west), -1),
   ((⟨3, 0, 4⟩, .east), 1 / 2),
   ((⟨3, 0, 4⟩, .north), -1 / 2),
   ((⟨3, 0, 4⟩, .south), 1),
   ((⟨3, 0, 4⟩, .west), -1),
   ((⟨3, 0, 5⟩, .east), -1 / 2),
   ((⟨3, 0, 5⟩, .north), 1),
   ((⟨3, 0, 5⟩, .south), -1 / 2),
   ((⟨3, 0, 5⟩, .west), 1),
   ((⟨3, 0, 6⟩, .south), 1),
   ((⟨3, 0, 6⟩, .west), 1),
   ((⟨3, 0, 7⟩, .north), 1),
   ((⟨3, 0, 7⟩, .west), -1),
   ((⟨3, 1, 0⟩, .east), -1),
   ((⟨3, 1, 0⟩, .north), 1 / 2),
   ((⟨3, 1, 0⟩, .south), -1),
   ((⟨3, 1, 0⟩, .west), 1 / 2),
   ((⟨3, 1, 1⟩, .east), 1),
   ((⟨3, 1, 1⟩, .north), -1),
   ((⟨3, 1, 1⟩, .south), 1 / 2),
   ((⟨3, 1, 1⟩, .west), -1 / 2),
   ((⟨3, 1, 2⟩, .east), 1),
   ((⟨3, 1, 2⟩, .south), -1),
   ((⟨3, 1, 3⟩, .east), -1),
   ((⟨3, 1, 3⟩, .north), -1),
   ((⟨3, 1, 4⟩, .east), -1),
   ((⟨3, 1, 4⟩, .north), 1 / 2),
   ((⟨3, 1, 4⟩, .south), -1),
   ((⟨3, 1, 4⟩, .west), 1 / 2),
   ((⟨3, 1, 5⟩, .east), 1),
   ((⟨3, 1, 5⟩, .north), -1),
   ((⟨3, 1, 5⟩, .south), 1 / 2),
   ((⟨3, 1, 5⟩, .west), -1 / 2),
   ((⟨3, 1, 6⟩, .east), 1),
   ((⟨3, 1, 6⟩, .south), -1),
   ((⟨3, 1, 7⟩, .east), -1),
   ((⟨3, 1, 7⟩, .north), -1),
   ((⟨3, 2, 0⟩, .south), -1),
   ((⟨3, 2, 0⟩, .west), -1),
   ((⟨3, 2, 1⟩, .north), -1),
   ((⟨3, 2, 1⟩, .west), 1),
   ((⟨3, 2, 2⟩, .east), -1 / 2),
   ((⟨3, 2, 2⟩, .north), 1 / 2),
   ((⟨3, 2, 2⟩, .south), -1),
   ((⟨3, 2, 2⟩, .west), 1),
   ((⟨3, 2, 3⟩, .east), 1 / 2),
   ((⟨3, 2, 3⟩, .north), -1),
   ((⟨3, 2, 3⟩, .south), 1 / 2),
   ((⟨3, 2, 3⟩, .west), -1),
   ((⟨3, 2, 4⟩, .south), -1),
   ((⟨3, 2, 4⟩, .west), -1),
   ((⟨3, 2, 5⟩, .north), -1),
   ((⟨3, 2, 5⟩, .west), 1),
   ((⟨3, 2, 6⟩, .east), -1 / 2),
   ((⟨3, 2, 6⟩, .north), 1 / 2),
   ((⟨3, 2, 6⟩, .south), -1),
   ((⟨3, 2, 6⟩, .west), 1),
   ((⟨3, 2, 7⟩, .east), 1 / 2),
   ((⟨3, 2, 7⟩, .north), -1),
   ((⟨3, 2, 7⟩, .south), 1 / 2),
   ((⟨3, 2, 7⟩, .west), -1),
   ((⟨3, 3, 0⟩, .east), -1),
   ((⟨3, 3, 0⟩, .south), 1),
   ((⟨3, 3, 1⟩, .east), 1),
   ((⟨3, 3, 1⟩, .north), 1),
   ((⟨3, 3, 2⟩, .east), 1),
   ((⟨3, 3, 2⟩, .north), -1 / 2),
   ((⟨3, 3, 2⟩, .south), 1),
   ((⟨3, 3, 2⟩, .west), -1 / 2),
   ((⟨3, 3, 3⟩, .east), -1),
   ((⟨3, 3, 3⟩, .north), 1),
   ((⟨3, 3, 3⟩, .south), -1 / 2),
   ((⟨3, 3, 3⟩, .west), 1 / 2),
   ((⟨3, 3, 4⟩, .east), -1),
   ((⟨3, 3, 4⟩, .south), 1),
   ((⟨3, 3, 5⟩, .east), 1),
   ((⟨3, 3, 5⟩, .north), 1),
   ((⟨3, 3, 6⟩, .east), 1),
   ((⟨3, 3, 6⟩, .north), -1 / 2),
   ((⟨3, 3, 6⟩, .south), 1),
   ((⟨3, 3, 6⟩, .west), -1 / 2),
   ((⟨3, 3, 7⟩, .east), -1),
   ((⟨3, 3, 7⟩, .north), 1),
   ((⟨3, 3, 7⟩, .south), -1 / 2),
   ((⟨3, 3, 7⟩, .west), 1 / 2),
   ((⟨3, 4, 0⟩, .east), 1 / 2),
   ((⟨3, 4, 0⟩, .north), -1 / 2),
   ((⟨3, 4, 0⟩, .south), 1),
   ((⟨3, 4, 0⟩, .west), -1),
   ((⟨3, 4, 1⟩, .east), -1 / 2),
   ((⟨3, 4, 1⟩, .north), 1),
   ((⟨3, 4, 1⟩, .south), -1 / 2),
   ((⟨3, 4, 1⟩, .west), 1),
   ((⟨3, 4, 2⟩, .south), 1),
   ((⟨3, 4, 2⟩, .west), 1),
   ((⟨3, 4, 3⟩, .north), 1),
   ((⟨3, 4, 3⟩, .west), -1),
   ((⟨3, 4, 4⟩, .east), 1 / 2),
   ((⟨3, 4, 4⟩, .north), -1 / 2),
   ((⟨3, 4, 4⟩, .south), 1),
   ((⟨3, 4, 4⟩, .west), -1),
   ((⟨3, 4, 5⟩, .east), -1 / 2),
   ((⟨3, 4, 5⟩, .north), 1),
   ((⟨3, 4, 5⟩, .south), -1 / 2),
   ((⟨3, 4, 5⟩, .west), 1),
   ((⟨3, 4, 6⟩, .south), 1),
   ((⟨3, 4, 6⟩, .west), 1),
   ((⟨3, 4, 7⟩, .north), 1),
   ((⟨3, 4, 7⟩, .west), -1),
   ((⟨3, 5, 0⟩, .east), -1),
   ((⟨3, 5, 0⟩, .north), 1 / 2),
   ((⟨3, 5, 0⟩, .south), -1),
   ((⟨3, 5, 0⟩, .west), 1 / 2),
   ((⟨3, 5, 1⟩, .east), 1),
   ((⟨3, 5, 1⟩, .north), -1),
   ((⟨3, 5, 1⟩, .south), 1 / 2),
   ((⟨3, 5, 1⟩, .west), -1 / 2),
   ((⟨3, 5, 2⟩, .east), 1),
   ((⟨3, 5, 2⟩, .south), -1),
   ((⟨3, 5, 3⟩, .east), -1),
   ((⟨3, 5, 3⟩, .north), -1),
   ((⟨3, 5, 4⟩, .east), -1),
   ((⟨3, 5, 4⟩, .north), 1 / 2),
   ((⟨3, 5, 4⟩, .south), -1),
   ((⟨3, 5, 4⟩, .west), 1 / 2),
   ((⟨3, 5, 5⟩, .east), 1),
   ((⟨3, 5, 5⟩, .north), -1),
   ((⟨3, 5, 5⟩, .south), 1 / 2),
   ((⟨3, 5, 5⟩, .west), -1 / 2),
   ((⟨3, 5, 6⟩, .east), 1),
   ((⟨3, 5, 6⟩, .south), -1),
   ((⟨3, 5, 7⟩, .east), -1),
   ((⟨3, 5, 7⟩, .north), -1),
   ((⟨3, 6, 0⟩, .south), -1),
   ((⟨3, 6, 0⟩, .west), -1),
   ((⟨3, 6, 1⟩, .north), -1),
   ((⟨3, 6, 1⟩, .west), 1),
   ((⟨3, 6, 2⟩, .east), -1 / 2),
   ((⟨3, 6, 2⟩, .north), 1 / 2),
   ((⟨3, 6, 2⟩, .south), -1),
   ((⟨3, 6, 2⟩, .west), 1),
   ((⟨3, 6, 3⟩, .east), 1 / 2),
   ((⟨3, 6, 3⟩, .north), -1),
   ((⟨3, 6, 3⟩, .south), 1 / 2),
   ((⟨3, 6, 3⟩, .west), -1),
   ((⟨3, 6, 4⟩, .south), -1),
   ((⟨3, 6, 4⟩, .west), -1),
   ((⟨3, 6, 5⟩, .north), -1),
   ((⟨3, 6, 5⟩, .west), 1),
   ((⟨3, 6, 6⟩, .east), -1 / 2),
   ((⟨3, 6, 6⟩, .north), 1 / 2),
   ((⟨3, 6, 6⟩, .south), -1),
   ((⟨3, 6, 6⟩, .west), 1),
   ((⟨3, 6, 7⟩, .east), 1 / 2),
   ((⟨3, 6, 7⟩, .north), -1),
   ((⟨3, 6, 7⟩, .south), 1 / 2),
   ((⟨3, 6, 7⟩, .west), -1),
   ((⟨3, 7, 0⟩, .east), -1),
   ((⟨3, 7, 0⟩, .south), 1),
   ((⟨3, 7, 1⟩, .east), 1),
   ((⟨3, 7, 1⟩, .north), 1),
   ((⟨3, 7, 2⟩, .east), 1),
   ((⟨3, 7, 2⟩, .north), -1 / 2),
   ((⟨3, 7, 2⟩, .south), 1),
   ((⟨3, 7, 2⟩, .west), -1 / 2),
   ((⟨3, 7, 3⟩, .east), -1),
   ((⟨3, 7, 3⟩, .north), 1),
   ((⟨3, 7, 3⟩, .south), -1 / 2),
   ((⟨3, 7, 3⟩, .west), 1 / 2),
   ((⟨3, 7, 4⟩, .east), -1),
   ((⟨3, 7, 4⟩, .south), 1),
   ((⟨3, 7, 5⟩, .east), 1),
   ((⟨3, 7, 5⟩, .north), 1),
   ((⟨3, 7, 6⟩, .east), 1),
   ((⟨3, 7, 6⟩, .north), -1 / 2),
   ((⟨3, 7, 6⟩, .south), 1),
   ((⟨3, 7, 6⟩, .west), -1 / 2),
   ((⟨3, 7, 7⟩, .east), -1),
   ((⟨3, 7, 7⟩, .north), 1),
   ((⟨3, 7, 7⟩, .south), -1 / 2),
   ((⟨3, 7, 7⟩, .west), 1 / 2)]

/-- The constant `5` of `jointChange_le_five` is attained on the level-two checkerboard, with rings
to torus neighbours (`torusAcross`): eight parents, thirty-two rings with jumps `±1`, thirty-two
kept cells, each in the kept pairs of exactly two rings. The fresh and coarsened lists are
balanced tilings of the unit square; the rings of parents on its boundary wrap around. -/
theorem joint_changeSq_five_attained :
    RingConsistent checkerFresh checkerParents checkerRings ∧
      RingStructured checkerParents checkerRings ∧ (ringKept checkerRings).length = 32 ∧
      (checkerParents.map (parentChange checkerFresh)).sum = 1 / 4 ∧
      jointChange checkerFresh checkerParents checkerRings = 5 / 4 ∧
      checkerParents.length = 8 ∧ checkerRings.length = 32 ∧
      (∀ r ∈ checkerRings, ringAmp checkerFresh r = 1 ∨ ringAmp checkerFresh r = -1) ∧
      (∀ c ∈ ringKept checkerRings, (checkerRings.filter fun r =>
        decide (c = (near r.2.1 r.2.2).1 ∨ c = (near r.2.1 r.2.2).2)).length = 2) ∧
      Tiles 3 checkerMesh ∧ Balanced 3 checkerMesh ∧
      Tiles 3 (checkerParents.foldl coarsen checkerMesh) ∧
      Balanced 3 (checkerParents.foldl coarsen checkerMesh) ∧
      FreshParents checkerMesh checkerParents ∧
      RingSurvives checkerMesh checkerParents checkerRings := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The constant `5` of `coarsenField_change_le_five` is attained by the checkerboard: every kept
cell survives, and the squared change from the fresh field to `coarsenField` is five times the
parent changes. Obtained by `jointChange_eq_energy` from `joint_changeSq_five_attained`, not by
evaluation. -/
theorem coarsenField_change_five_attained :
    energy checkerMesh
        (onFresh checkerParents (coarsenField checkerFresh checkerParents checkerRings))
        checkerFresh = 5 * (checkerParents.map (parentChange checkerFresh)).sum := by
  obtain ⟨-, -, -, hp, hj, -, -, -, -, -, -, -, -, hf, hs⟩ := joint_changeSq_five_attained
  rw [jointChange_eq_energy _ hf hs, hj, hp]
  norm_num

/-! ## Control: rings to removed children -/

/-- Unit square, level one, with the two lower quarters refined. -/
def reciprocalMesh : List Cell :=
  Cell.children ⟨1, 0, 0⟩ ++ Cell.children ⟨1, 1, 0⟩ ++ [⟨1, 0, 1⟩, ⟨1, 1, 1⟩]

def reciprocalParents : List Cell := [⟨1, 0, 0⟩, ⟨1, 1, 0⟩]

/-- Each parent rings the other across their shared side. -/
def reciprocalRings : List Ring := [(⟨1, 0, 0⟩, .east, ⟨1, 1, 0⟩), (⟨1, 1, 0⟩, .west, ⟨1, 0, 0⟩)]

/-- Interface normals `1` and `-1`, zero normals on every other side of the refined quarters. -/
def reciprocalFresh : Field := table
  [((⟨2, 1, 0⟩, .east), 1), ((⟨2, 1, 0⟩, .north), -1),
   ((⟨2, 1, 1⟩, .east), -1), ((⟨2, 1, 1⟩, .south), -1),
   ((⟨2, 2, 0⟩, .west), 1), ((⟨2, 2, 0⟩, .north), 1),
   ((⟨2, 2, 1⟩, .west), -1), ((⟨2, 2, 1⟩, .south), 1)]

/-- Control for `RingSurvives`. Two adjacent parents ring each other, so every kept cell is a child
of a parent. The mesh is a balanced tiling, the fresh field is strongly tied, and
`FreshParents`, `RingConsistent` and `RingStructured` hold, but `RingSurvives` fails: the ledger
`jointChange` is `1/3` while the change from the fresh field to `coarsenField` is the parent
change `1/6`. -/
theorem reciprocal_rings_control :
    Tiles 2 reciprocalMesh ∧ Balanced 2 reciprocalMesh ∧ Strong 2 reciprocalMesh reciprocalFresh ∧
      (∀ r ∈ reciprocalRings, r.1.across r.2.1 = some r.2.2) ∧
      FreshParents reciprocalMesh reciprocalParents ∧
      RingConsistent reciprocalFresh reciprocalParents reciprocalRings ∧
      RingStructured reciprocalParents reciprocalRings ∧
      ¬ RingSurvives reciprocalMesh reciprocalParents reciprocalRings ∧
      (∀ c ∈ ringKept reciprocalRings, ∃ P ∈ reciprocalParents, c ∈ P.children) ∧
      (reciprocalParents.map (parentChange reciprocalFresh)).sum = 1 / 6 ∧
      jointChange reciprocalFresh reciprocalParents reciprocalRings = 1 / 3 ∧
      energy reciprocalMesh
          (onFresh reciprocalParents
            (coarsenField reciprocalFresh reciprocalParents reciprocalRings))
          reciprocalFresh = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.Quadtree
