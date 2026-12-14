import Navier.HangingFaceFlux.NineCell.DualGap

/-! O1 and O3: controls for `DualGap` with exact rational duals, lifted from the planar
`Quadtree.DualGapControls`. `uniform 1` is a balanced tiling; the other leaf lists are controls
for dropped hypotheses: a list with a repeated leaf and a loop of four cubes around an edge that
fails `Incidence.Covers`. Finite facts are closed by `decide +kernel`; the statements about all
competitors apply the theorems of `DualGap`.

* `uniform_zero_optimal`: on `uniform 1` with target `unitFlow`, the values of `θ = -x` at the
  cube and face centres give a strong dual with gap `0` at the zero field, so every strongly tied
  field with the data of zero has mismatch at least `1`, the mismatch of zero.
* `jump_control`: a dual whose traces jump across an equal-level face has gap `0` at the
  circulation `circ` of the bottom layer, whose mismatch `1/3` exceeds that of zero; the strong
  inequality fails without `StrongDual`.
* `nodup_control`: with the cube `(1,0,0,0)` repeated, every hypothesis but `L.Nodup` holds in
  both classes and `energy u - gap u = 1/96 > 0 = energy v`. `covers_control`: on four cubes
  around the edge `x = y = 1/2`, every hypothesis of the hanging-sum class but
  `Incidence.Covers` holds and `energy u - gap u = 1/512 > 0 = energy v`. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap

open Cube

/-- Finite table of nonzero face values; for a repeated key the first entry is used. -/
def ftable (t : List ((Cube × Fin 6) × ℚ)) : Flux := fun K f => (t.lookup (K, f)).getD 0

def zeroFlux : Flux := fun _ _ => 0

def zeroDual : Dual := ⟨fun _ => 0, zeroFlux⟩

/-- Normal `1` on both `x` faces of every cube. -/
def unitFlow : Flux := fun _ f => if f = 0 ∨ f = 1 then 1 else 0

/-- The values of `θ = -x` at the cube centres and face centres. -/
def xDual : Dual where
  potential K := -((K.i : ℚ) + 1 / 2) / 2 ^ K.l
  trace K f := match f with
    | 0 => -(K.i : ℚ) / 2 ^ K.l
    | 1 => -((K.i : ℚ) + 1) / 2 ^ K.l
    | _ => -((K.i : ℚ) + 1 / 2) / 2 ^ K.l

/-! ## The uniform mesh -/

theorem uniform_facts :
    Tiles 1 (uniform 1) ∧ Balanced 1 0 (uniform 1) ∧ (uniform 1).Nodup ∧
      StrongDual 1 (uniform 1) xDual ∧ Strong 1 (uniform 1) zeroFlux ∧
      energy (uniform 1) zeroFlux unitFlow = 1 ∧ gap 1 (uniform 1) zeroFlux unitFlow xDual = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- (a) On `uniform 1` with target `unitFlow`, `θ = -x` is a strong dual with gap `0` at the zero
field, whose mismatch is `1`; every strongly tied field with the data of zero has mismatch at
least `1`. -/
theorem uniform_zero_optimal :
    Tiles 1 (uniform 1) ∧ Balanced 1 0 (uniform 1) ∧ StrongDual 1 (uniform 1) xDual ∧
      energy (uniform 1) zeroFlux unitFlow = 1 ∧ gap 1 (uniform 1) zeroFlux unitFlow xDual = 0 ∧
      ∀ v, Strong 1 (uniform 1) v → SameData 1 (uniform 1) zeroFlux v →
        1 ≤ energy (uniform 1) v unitFlow := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := uniform_facts
  refine ⟨h1, h2, h4, h6, h7, fun v hv hs => ?_⟩
  rw [← h6]
  exact energy_le_of_gap_eq_zero_strong h3 h4 h5 hv hs h7

/-! ## Admissibility of the strong dual is needed -/

/-- The circulation of the four cubes of the bottom layer of `uniform 1` about the line
`x = y = 1/2`, with zero `z` normals. -/
def circ : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), 1), ((⟨1, 0, 0, 0⟩, 3), -1), ((⟨1, 1, 0, 0⟩, 0), 1), ((⟨1, 1, 0, 0⟩, 3), 1),
   ((⟨1, 0, 1, 0⟩, 1), -1), ((⟨1, 0, 1, 0⟩, 2), -1), ((⟨1, 1, 1, 0⟩, 0), -1),
   ((⟨1, 1, 1, 0⟩, 2), 1)]

/-- With zero potentials, the traces `sgn f * side K * (2 c_f + c_f') / 6` of `circ`. Across the
face of `(1,0,0,0)` and `(1,1,0,0)` they are `1/6` and `-1/6` (`jump_control`). -/
def jumpDual : Dual where
  potential _ := 0
  trace K f := sgn f * side K * (2 * circ K f + circ K (partner f)) / 6

/-- (c) Control: without `StrongDual` the strong inequality fails. `circ` and zero are strongly
tied with the same data; `jumpDual` is not a strong dual, has gap `0` at `circ`, and the mismatch
`1/3` of `circ` against zero exceeds the mismatch `0` of zero. -/
theorem jump_control :
    Tiles 1 (uniform 1) ∧ (uniform 1).Nodup ∧ Strong 1 (uniform 1) circ ∧
      Strong 1 (uniform 1) zeroFlux ∧ SameData 1 (uniform 1) circ zeroFlux ∧
      ¬ StrongDual 1 (uniform 1) jumpDual ∧
      jumpDual.trace ⟨1, 0, 0, 0⟩ 1 = 1 / 6 ∧ jumpDual.trace ⟨1, 1, 0, 0⟩ 0 = -1 / 6 ∧
      gap 1 (uniform 1) circ zeroFlux jumpDual = 0 ∧ energy (uniform 1) circ zeroFlux = 1 / 3 ∧
      energy (uniform 1) zeroFlux zeroFlux = 0 ∧
      ¬ energy (uniform 1) circ zeroFlux - gap 1 (uniform 1) circ zeroFlux jumpDual ≤
        energy (uniform 1) zeroFlux zeroFlux := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The list and area hypotheses are needed -/

/-- `uniform 1` with the cube `(1,0,0,0)` repeated. -/
def repeatedCube : List Cube := uniform 1 ++ [⟨1, 0, 0, 0⟩]

/-- Zero potentials and trace `1/24` on both slots of the interface of `(1,0,0,0)` and
`(1,1,0,0)`. -/
def repeatedDual : Dual where
  potential _ := 0
  trace := ftable [((⟨1, 0, 0, 0⟩, 1), 1 / 24), ((⟨1, 1, 0, 0⟩, 0), 1 / 24)]

/-- Control: without `L.Nodup` both bounds fail. On `repeatedCube`, for `u = circ`,
`v = q = zeroFlux` and `repeatedDual`, every other hypothesis of `energy_sub_gap_le_of_strong` and
of `energy_sub_gap_le_of_hangingSum` holds, and `energy u - gap u = 5/12 - 13/32 = 1/96` exceeds
`energy v = 0`. -/
theorem nodup_control :
    ¬ repeatedCube.Nodup ∧ (cubeIncidence 1).Covers repeatedCube.toFinset ∧
      StrongDual 1 repeatedCube repeatedDual ∧ HangingSumDual 1 repeatedCube repeatedDual ∧
      Strong 1 repeatedCube circ ∧ Strong 1 repeatedCube zeroFlux ∧
      HangingSum 1 repeatedCube circ ∧ HangingSum 1 repeatedCube zeroFlux ∧
      SameData 1 repeatedCube circ zeroFlux ∧
      energy repeatedCube circ zeroFlux = 5 / 12 ∧
      gap 1 repeatedCube circ zeroFlux repeatedDual = 13 / 32 ∧
      energy repeatedCube zeroFlux zeroFlux = 0 ∧
      energy repeatedCube circ zeroFlux - gap 1 repeatedCube circ zeroFlux repeatedDual =
        1 / 96 ∧
      ¬ energy repeatedCube circ zeroFlux - gap 1 repeatedCube circ zeroFlux repeatedDual ≤
        energy repeatedCube zeroFlux zeroFlux := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The cube `(1,0,0,0)` and the level-two cubes `(2,2,1,0)`, `(2,2,2,0)`, `(2,1,2,0)` around the
edge `x = y = 1/2`, `0 ≤ z ≤ 1/4`; `Incidence.Covers` fails on them (`covers_control`). -/
def loopCubes : List Cube := [⟨1, 0, 0, 0⟩, ⟨2, 2, 1, 0⟩, ⟨2, 2, 2, 0⟩, ⟨2, 1, 2, 0⟩]

/-- Flow around the loop, with normals of magnitude `1/4` on the faces of `(1,0,0,0)` it crosses
and `1` on the faces of the small cubes. -/
def loopFlow : Flux := ftable
  [((⟨1, 0, 0, 0⟩, 1), 1 / 4), ((⟨1, 0, 0, 0⟩, 3), -1 / 4),
   ((⟨2, 2, 1, 0⟩, 0), 1), ((⟨2, 2, 1, 0⟩, 3), 1),
   ((⟨2, 2, 2, 0⟩, 2), 1), ((⟨2, 2, 2, 0⟩, 0), -1),
   ((⟨2, 1, 2, 0⟩, 1), -1), ((⟨2, 1, 2, 0⟩, 2), -1)]

/-- Zero potentials and trace `-1/24` on both slots of the interface of `(1,0,0,0)` and
`(2,2,1,0)`. -/
def loopDual : Dual where
  potential _ := 0
  trace := ftable [((⟨1, 0, 0, 0⟩, 1), -1 / 24), ((⟨2, 2, 1, 0⟩, 0), -1 / 24)]

/-- Control: without `Incidence.Covers` the hanging-sum bound fails. On `loopCubes`, for
`u = loopFlow`, `v = q = zeroFlux` and `loopDual`, every other hypothesis of
`energy_sub_gap_le_of_hangingSum` holds, and `energy u - gap u = 7/192 - 53/1536 = 1/512` exceeds
`energy v = 0`. `loopFlow` is not strongly tied, so the strong bound does not apply. -/
theorem covers_control :
    loopCubes.Nodup ∧ ¬ (cubeIncidence 2).Covers loopCubes.toFinset ∧
      HangingSumDual 2 loopCubes loopDual ∧ HangingSum 2 loopCubes loopFlow ∧
      HangingSum 2 loopCubes zeroFlux ∧ SameData 2 loopCubes loopFlow zeroFlux ∧
      ¬ Strong 2 loopCubes loopFlow ∧
      energy loopCubes loopFlow zeroFlux = 7 / 192 ∧
      gap 2 loopCubes loopFlow zeroFlux loopDual = 53 / 1536 ∧
      energy loopCubes zeroFlux zeroFlux = 0 ∧
      energy loopCubes loopFlow zeroFlux - gap 2 loopCubes loopFlow zeroFlux loopDual =
        1 / 512 ∧
      ¬ energy loopCubes loopFlow zeroFlux - gap 2 loopCubes loopFlow zeroFlux loopDual ≤
        energy loopCubes zeroFlux zeroFlux := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.NineCell.Octree.DualGap
