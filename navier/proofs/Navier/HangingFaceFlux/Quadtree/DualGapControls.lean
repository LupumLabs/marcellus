import Navier.HangingFaceFlux.Quadtree.DualGap
import Navier.HangingFaceFlux.Quadtree.Counterexamples
import Navier.HangingFaceFlux.Quadtree.WeakCharts

/-! Controls for `DualGap` with exact rational duals. `quarterMesh`, `diagonalMesh` and
`sevenMesh` are balanced tilings, decided here or reused from `Counterexamples`. The other cell
lists are controls for dropped hypotheses and are not balanced tilings: a list with a repeated
leaf, a loop that fails side coverage, and an unbalanced tiling. Finite facts are closed by
`decide +kernel`; the statements about all competitors or all duals apply the theorems of
`DualGap`.

* Uniform four-quarter mesh, target `unitFlow`: the cell and side means of `θ = -x` give a strong
  dual with gap `0` at the zero field, so the least strong mismatch with zero data is `1`.
* `diagonalMesh`, target `centreTarget`: zero has least mismatch among the strongly tied frozen
  competitors of every chart, yet every strong dual has gap at least `8/3` at zero; the zero dual
  attains `8/3` and has gap `0` at the target. With the target shifted by `unitFlow`, `θ = -x`
  has gap `0` at `centreTarget` (mismatch `1`) and gap `8/3` at zero (mismatch `11/3`).
* A dual whose traces jump across equal-level sides has gap `0` at the circulation of the four
  quarters, whose mismatch `2/3` exceeds that of zero: the strong inequality fails without
  `StrongDual`.
* `sevenMesh`: a split target whose strong optimum (mismatch `1303/6144`) and hanging-sum optimum
  (mismatch `17/128`) differ, each with a dual of its class with gap `0`; every hanging-sum dual
  has gap at least `487/6144` at the strong optimum, and the strong dual fails the hanging-sum
  inequality.
* Dropping a list hypothesis: with the south-west quarter repeated, every hypothesis but
  `L.Nodup` holds in both classes and `energy u - gap u = 1/64 > 0 = energy v`; on four cells
  around `(1/2, 1/2)`, every hypothesis of the hanging-sum class but `Incidence.Covers` holds and
  `energy u - gap u = 1/320 > 0 = energy v`.
* Both `Weak` and `HangingSum` hold for the `WeakCharts` target and for the split of
  `sevenMesh`; on a tiling with a level jump of two, which is not balanced, a field satisfies
  `Weak` and not `HangingSum`. -/

namespace Navier.HangingFaceFlux.Quadtree.DualGap

open RepairContract.OldOptimum (Side)
open Cell

/-- Finite table of nonzero cell values; for a repeated key the first entry is used. -/
def cellTable (t : List (Cell × ℚ)) : Cell → ℚ := fun c => (t.lookup c).getD 0

def zeroDual : Dual := ⟨fun _ => 0, fun _ _ => 0⟩

/-- The values of `θ = -x` at the cell centres and side midpoints. -/
def xDual : Dual where
  potential K := -((K.i : ℚ) + 1 / 2) / 2 ^ K.l
  trace K s := match s with
    | .west => -(K.i : ℚ) / 2 ^ K.l
    | .east => -((K.i : ℚ) + 1) / 2 ^ K.l
    | .south | .north => -((K.i : ℚ) + 1 / 2) / 2 ^ K.l

/-! ## Uniform mesh -/

/-- The four level-one quarters of the unit square. -/
def quarterMesh : List Cell := Cell.children ⟨0, 0, 0⟩

theorem quarter_facts :
    Tiles 1 quarterMesh ∧ Balanced 1 quarterMesh ∧ quarterMesh.Nodup ∧
      StrongDual 1 quarterMesh xDual ∧ Strong 1 quarterMesh zeroField ∧
      energy quarterMesh zeroField unitFlow = 1 ∧
      gap 1 quarterMesh zeroField unitFlow xDual = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- (a) On the four quarters with target `unitFlow`, `θ = -x` is a strong dual with gap `0` at
the zero field, whose mismatch is `1`; every strongly tied field with the data of zero has
mismatch at least `1`. -/
theorem quarter_zero_optimal :
    Tiles 1 quarterMesh ∧ Balanced 1 quarterMesh ∧ StrongDual 1 quarterMesh xDual ∧
      energy quarterMesh zeroField unitFlow = 1 ∧
      gap 1 quarterMesh zeroField unitFlow xDual = 0 ∧
      ∀ v, Strong 1 quarterMesh v → SameData 1 quarterMesh zeroField v →
        1 ≤ energy quarterMesh v unitFlow := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := quarter_facts
  refine ⟨h1, h2, h4, h6, h7, fun v hv hs => ?_⟩
  rw [← h6]
  exact energy_le_of_gap_eq_zero_strong h3 h4 h5 hv hs h7

/-! ## The diagonal mesh -/

theorem diagonal_zero_dual_facts :
    diagonalMesh.Nodup ∧ StrongDual 2 diagonalMesh zeroDual ∧ Strong 2 diagonalMesh zeroField ∧
      gap 2 diagonalMesh centreTarget centreTarget zeroDual = 0 ∧
      gap 2 diagonalMesh zeroField centreTarget zeroDual = 8 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- (b) On the balanced tiling `diagonalMesh` with target `centreTarget`, zero is the minimum over
the strongly tied frozen competitors of every chart and has mismatch `8/3`, while every strong
dual has gap at least `8/3` at zero. The zero dual has gap `0` at `centreTarget` and `8/3` at
zero. -/
theorem diagonal_gap_sees_excess :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧
      (∀ p ∈ charts diagonalMesh, ∀ B, p.1.across p.2 = some B → ∀ v,
        Competitor p.1 p.2 B zeroField v → StrongTied p.1 p.2 B v →
          energy diagonalMesh zeroField centreTarget ≤ energy diagonalMesh v centreTarget) ∧
      energy diagonalMesh zeroField centreTarget = 8 / 3 ∧
      gap 2 diagonalMesh centreTarget centreTarget zeroDual = 0 ∧
      gap 2 diagonalMesh zeroField centreTarget zeroDual = 8 / 3 ∧
      ∀ dual, StrongDual 2 diagonalMesh dual →
        8 / 3 ≤ gap 2 diagonalMesh zeroField centreTarget dual := by
  obtain ⟨t1, t2, -, t4, t5, t6, t7, t8⟩ := chartwise_optimal_not_global
  obtain ⟨n, -, z, g1, g2⟩ := diagonal_zero_dual_facts
  refine ⟨t1, t2, t4, t7, g1, g2, fun dual hd => ?_⟩
  have := excess_le_gap_of_strong n hd z t5 t6 (q := centreTarget)
  rw [t7, t8] at this
  linarith

/-- The target of `chartwise_optimal_not_global` plus the unit `x`-flow. -/
def shiftedTarget : Field := centreTarget + unitFlow

theorem diagonal_shifted_facts :
    StrongDual 2 diagonalMesh xDual ∧ ¬ HangingSumDual 2 diagonalMesh xDual ∧
      energy diagonalMesh centreTarget shiftedTarget = 1 ∧
      gap 2 diagonalMesh centreTarget shiftedTarget xDual = 0 ∧
      energy diagonalMesh zeroField shiftedTarget = 11 / 3 ∧
      gap 2 diagonalMesh zeroField shiftedTarget xDual = 8 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- (b′) On `diagonalMesh` with target `shiftedTarget`, `θ = -x` is a strong dual, not a
hanging-sum dual, with gap `0` at `centreTarget`: every strongly tied field with the data of
`centreTarget` has mismatch at least `1`, attained there. The zero field has the same data,
mismatch `11/3` and gap `8/3`. -/
theorem diagonal_shifted_optimal :
    StrongDual 2 diagonalMesh xDual ∧ gap 2 diagonalMesh centreTarget shiftedTarget xDual = 0 ∧
      energy diagonalMesh centreTarget shiftedTarget = 1 ∧
      SameData 2 diagonalMesh zeroField centreTarget ∧
      energy diagonalMesh zeroField shiftedTarget = 11 / 3 ∧
      gap 2 diagonalMesh zeroField shiftedTarget xDual = 8 / 3 ∧
      ∀ v, Strong 2 diagonalMesh v → SameData 2 diagonalMesh centreTarget v →
        1 ≤ energy diagonalMesh v shiftedTarget := by
  obtain ⟨-, -, -, -, t5, t6, -, -⟩ := chartwise_optimal_not_global
  obtain ⟨n, -, -, -, -⟩ := diagonal_zero_dual_facts
  obtain ⟨d1, -, d3, d4, d5, d6⟩ := diagonal_shifted_facts
  refine ⟨d1, d4, d3, t6, d5, d6, fun v hv hs => ?_⟩
  rw [← d3]
  exact energy_le_of_gap_eq_zero_strong n d1 t5 hv hs d4

/-! ## Admissibility of the strong dual is needed -/

/-- With zero potentials, the traces `sgn s * side K * (2 u_s + u_s̄) / 6` of the circulation
`u` of the four quarters. They jump across every interior side. -/
def jumpDual : Dual where
  potential _ := 0
  trace K s := sgn s * side K * (2 * circ ⟨0, 0, 0⟩ K s + circ ⟨0, 0, 0⟩ K (opposite s)) / 6

/-- (c) Control: without `StrongDual` the strong inequality fails. The circulation of the four
quarters and zero are strongly tied with the same data; `jumpDual` is not a strong dual, has
gap `0` at the circulation, and the circulation's mismatch `2/3` against zero exceeds the
mismatch `0` of zero. -/
theorem jump_control :
    Tiles 1 quarterMesh ∧ Balanced 1 quarterMesh ∧ quarterMesh.Nodup ∧
      Strong 1 quarterMesh (circ ⟨0, 0, 0⟩) ∧ Strong 1 quarterMesh zeroField ∧
      SameData 1 quarterMesh (circ ⟨0, 0, 0⟩) zeroField ∧ ¬ StrongDual 1 quarterMesh jumpDual ∧
      jumpDual.trace ⟨1, 0, 0⟩ .east = 1 / 6 ∧ jumpDual.trace ⟨1, 1, 0⟩ .west = -1 / 6 ∧
      gap 1 quarterMesh (circ ⟨0, 0, 0⟩) zeroField jumpDual = 0 ∧
      energy quarterMesh (circ ⟨0, 0, 0⟩) zeroField = 2 / 3 ∧
      energy quarterMesh zeroField zeroField = 0 ∧
      ¬ energy quarterMesh (circ ⟨0, 0, 0⟩) zeroField -
          gap 1 quarterMesh (circ ⟨0, 0, 0⟩) zeroField jumpDual ≤
        energy quarterMesh zeroField zeroField := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Strong and hanging-sum optima -/

/-- Centre of `K` relative to the centre of the unit square. -/
def centreX (K : Cell) : ℚ := ((K.i : ℚ) + 1 / 2) / 2 ^ K.l - 1 / 2
def centreY (K : Cell) : ℚ := ((K.j : ℚ) + 1 / 2) / 2 ^ K.l - 1 / 2

/-- The values of `θ = (x - 1/2) (y - 1/2)` at the cell centres and side midpoints. `θ` vanishes
on the lines `x = 1/2` and `y = 1/2`, which carry both hanging faces of `sevenMesh`. -/
def saddleDual : Dual where
  potential K := centreX K * centreY K
  trace K s := match s with
    | .west => (centreX K - side K / 2) * centreY K
    | .east => (centreX K + side K / 2) * centreY K
    | .south => centreX K * (centreY K - side K / 2)
    | .north => centreX K * (centreY K + side K / 2)

/-- Minus the gradient of `θ = (x - 1/2) (y - 1/2)` at the cell centre. -/
def saddleFlow : Field := fun K s => match s with
  | .west | .east => -centreY K
  | .south | .north => -centreX K

/-- The split of the hanging east face of `(1,0,0)` plus `saddleFlow`. -/
def sevenTarget : Field := split .east ⟨1, 1, 0⟩ + saddleFlow

/-- A strongly tied field with least mismatch to `sevenTarget` among those with its data
(`seven_optima_differ`); the values come from an exact rational solve outside Lean. -/
def strongOptimum : Field := table
  [((⟨1, 0, 0⟩, .east), 3 / 64), ((⟨1, 0, 0⟩, .north), -3 / 64),
   ((⟨1, 0, 1⟩, .east), -3 / 64), ((⟨1, 0, 1⟩, .south), -3 / 64),
   ((⟨1, 1, 1⟩, .west), -3 / 64), ((⟨1, 1, 1⟩, .south), 3 / 64),
   ((⟨2, 2, 0⟩, .west), 3 / 64), ((⟨2, 2, 0⟩, .east), -13 / 128),
   ((⟨2, 2, 0⟩, .north), 19 / 128),
   ((⟨2, 3, 0⟩, .west), -13 / 128), ((⟨2, 3, 0⟩, .north), -13 / 128),
   ((⟨2, 3, 1⟩, .west), 19 / 128), ((⟨2, 3, 1⟩, .south), -13 / 128),
   ((⟨2, 3, 1⟩, .north), 3 / 64),
   ((⟨2, 2, 1⟩, .west), 3 / 64), ((⟨2, 2, 1⟩, .east), 19 / 128),
   ((⟨2, 2, 1⟩, .south), 19 / 128), ((⟨2, 2, 1⟩, .north), 3 / 64)]

/-- A strong dual with gap `0` at `strongOptimum`, from the same solve; its coarse hanging slots
are zero. -/
def strongOptimumDual : Dual where
  potential := cellTable
    [(⟨1, 0, 0⟩, 155 / 1024), (⟨1, 0, 1⟩, 11 / 1024), (⟨1, 1, 1⟩, 123 / 1024),
     (⟨2, 2, 0⟩, 383 / 3072), (⟨2, 3, 0⟩, -79 / 3072), (⟨2, 3, 1⟩, 163 / 3072),
     (⟨2, 2, 1⟩, 49 / 3072)]
  trace := table
    [((⟨1, 0, 0⟩, .west), 215 / 1024), ((⟨1, 0, 0⟩, .south), 223 / 1024),
     ((⟨1, 0, 0⟩, .north), 83 / 1024),
     ((⟨1, 0, 1⟩, .west), -49 / 1024), ((⟨1, 0, 1⟩, .east), 67 / 1024),
     ((⟨1, 0, 1⟩, .south), 83 / 1024), ((⟨1, 0, 1⟩, .north), -57 / 1024),
     ((⟨1, 1, 1⟩, .west), 67 / 1024), ((⟨1, 1, 1⟩, .east), 183 / 1024),
     ((⟨1, 1, 1⟩, .north), 191 / 1024),
     ((⟨2, 2, 0⟩, .west), 49 / 192), ((⟨2, 2, 0⟩, .east), 91 / 3072),
     ((⟨2, 2, 0⟩, .south), 37 / 256), ((⟨2, 2, 0⟩, .north), 71 / 1024),
     ((⟨2, 3, 0⟩, .west), 91 / 3072), ((⟨2, 3, 0⟩, .east), -59 / 768),
     ((⟨2, 3, 0⟩, .south), -35 / 512), ((⟨2, 3, 0⟩, .north), 13 / 1024),
     ((⟨2, 3, 1⟩, .west), 173 / 3072), ((⟨2, 3, 1⟩, .east), 67 / 1536),
     ((⟨2, 3, 1⟩, .south), 13 / 1024), ((⟨2, 3, 1⟩, .north), 51 / 512),
     ((⟨2, 2, 1⟩, .west), -95 / 1536), ((⟨2, 2, 1⟩, .east), 173 / 3072),
     ((⟨2, 2, 1⟩, .south), 71 / 1024)]

theorem seven_dual_facts :
    HangingSum 2 sevenMesh (split .east ⟨1, 1, 0⟩) ∧
      ¬ Strong 2 sevenMesh (split .east ⟨1, 1, 0⟩) ∧ Strong 2 sevenMesh strongOptimum ∧
      SameData 2 sevenMesh strongOptimum (split .east ⟨1, 1, 0⟩) ∧
      StrongDual 2 sevenMesh strongOptimumDual ∧ ¬ HangingSumDual 2 sevenMesh strongOptimumDual ∧
      HangingSumDual 2 sevenMesh saddleDual ∧
      energy sevenMesh strongOptimum sevenTarget = 1303 / 6144 ∧
      energy sevenMesh (split .east ⟨1, 1, 0⟩) sevenTarget = 17 / 128 ∧
      gap 2 sevenMesh strongOptimum sevenTarget strongOptimumDual = 0 ∧
      gap 2 sevenMesh (split .east ⟨1, 1, 0⟩) sevenTarget saddleDual = 0 ∧
      gap 2 sevenMesh strongOptimum sevenTarget saddleDual = 487 / 6144 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- (d) On the balanced tiling `sevenMesh` with target `sevenTarget`, the strong and hanging-sum
optima differ. `strongOptimum` has least mismatch `1303/6144` among the strongly tied fields with
its data, certified by `strongOptimumDual` with gap `0`; the split has least mismatch `17/128`
among the hanging-sum fields with its data, certified by `saddleDual` with gap `0`. The strong
optimum is a hanging-sum field with the same data, the split is not strongly tied, and every
hanging-sum dual has gap at least `487/6144` at the strong optimum, attained by `saddleDual`. -/
theorem seven_optima_differ :
    Tiles 2 sevenMesh ∧ Balanced 2 sevenMesh ∧
      (∀ v, Strong 2 sevenMesh v → SameData 2 sevenMesh strongOptimum v →
        1303 / 6144 ≤ energy sevenMesh v sevenTarget) ∧
      (∀ v, HangingSum 2 sevenMesh v → SameData 2 sevenMesh (split .east ⟨1, 1, 0⟩) v →
        17 / 128 ≤ energy sevenMesh v sevenTarget) ∧
      HangingSum 2 sevenMesh strongOptimum ∧
      SameData 2 sevenMesh strongOptimum (split .east ⟨1, 1, 0⟩) ∧
      ¬ Strong 2 sevenMesh (split .east ⟨1, 1, 0⟩) ∧ (17 / 128 : ℚ) < 1303 / 6144 ∧
      (∀ dual, HangingSumDual 2 sevenMesh dual →
        487 / 6144 ≤ gap 2 sevenMesh strongOptimum sevenTarget dual) ∧
      gap 2 sevenMesh strongOptimum sevenTarget saddleDual = 487 / 6144 := by
  obtain ⟨ht, hb, -⟩ := unweighted_source_sum_ne_zero
  have hnd := tiles_nodup ht
  have hcov := covers_of_tiles ht
  obtain ⟨s1, s2, s3, s4, s5, -, s7, e1, e2, g1, g2, g3⟩ := seven_dual_facts
  have hS := hangingSum_of_strong hcov s3
  refine ⟨ht, hb, fun v hv hs => ?_, fun v hv hs => ?_, hS, s4, s2, by norm_num,
    fun dual hd => ?_, g3⟩
  · rw [← e1]; exact energy_le_of_gap_eq_zero_strong hnd s5 s3 hv hs g1
  · rw [← e2]; exact energy_le_of_gap_eq_zero_hangingSum hnd hcov s7 s1 hv hs g2
  · have := excess_le_gap_of_hangingSum hnd hcov hd hS s1 s4 (q := sevenTarget)
    rw [e1, e2] at this
    linarith

/-- Control: without `HangingSumDual` the hanging-sum inequality fails. `strongOptimumDual` is a
strong dual, not a hanging-sum dual, with gap `0` at the hanging-sum field `strongOptimum`, and
the hanging-sum split with the same data has a smaller mismatch. -/
theorem seven_strong_dual_control :
    StrongDual 2 sevenMesh strongOptimumDual ∧ ¬ HangingSumDual 2 sevenMesh strongOptimumDual ∧
      HangingSum 2 sevenMesh strongOptimum ∧ HangingSum 2 sevenMesh (split .east ⟨1, 1, 0⟩) ∧
      SameData 2 sevenMesh strongOptimum (split .east ⟨1, 1, 0⟩) ∧
      ¬ energy sevenMesh strongOptimum sevenTarget -
          gap 2 sevenMesh strongOptimum sevenTarget strongOptimumDual ≤
        energy sevenMesh (split .east ⟨1, 1, 0⟩) sevenTarget := by
  obtain ⟨s1, -, s3, s4, s5, s6, -, e1, e2, g1, -, -⟩ := seven_dual_facts
  refine ⟨s5, s6, hangingSum_of_strong (covers_of_tiles unweighted_source_sum_ne_zero.1) s3, s1,
    s4, ?_⟩
  rw [e1, e2, g1]
  norm_num

/-! ## The list and length hypotheses are needed -/

/-- `quarterMesh` with the south-west quarter repeated. -/
def repeatedQuarter : List Cell := quarterMesh ++ [⟨1, 0, 0⟩]

/-- Zero potentials and trace `1/16` on both slots of the east interface of the south-west
quarter. -/
def repeatedDual : Dual where
  potential _ := 0
  trace := table [((⟨1, 0, 0⟩, .east), 1 / 16), ((⟨1, 1, 0⟩, .west), 1 / 16)]

/-- Control: without `L.Nodup` both bounds fail. On `repeatedQuarter`, for
`u = circ ⟨0, 0, 0⟩`, `v = q = zeroField` and `repeatedDual`, every other hypothesis of
`energy_sub_gap_le_of_strong` and of `energy_sub_gap_le_of_hangingSum` holds, and
`energy u - gap u = 5/6 - 157/192 = 1/64` exceeds `energy v = 0`. -/
theorem nodup_control :
    ¬ repeatedQuarter.Nodup ∧ (squareIncidence 1).Covers repeatedQuarter.toFinset ∧
      StrongDual 1 repeatedQuarter repeatedDual ∧ HangingSumDual 1 repeatedQuarter repeatedDual ∧
      Strong 1 repeatedQuarter (circ ⟨0, 0, 0⟩) ∧ Strong 1 repeatedQuarter zeroField ∧
      HangingSum 1 repeatedQuarter (circ ⟨0, 0, 0⟩) ∧ HangingSum 1 repeatedQuarter zeroField ∧
      SameData 1 repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField ∧
      energy repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField = 5 / 6 ∧
      gap 1 repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField repeatedDual = 157 / 192 ∧
      energy repeatedQuarter zeroField zeroField = 0 ∧
      energy repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField -
          gap 1 repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField repeatedDual = 1 / 64 ∧
      ¬ energy repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField -
          gap 1 repeatedQuarter (circ ⟨0, 0, 0⟩) zeroField repeatedDual ≤
        energy repeatedQuarter zeroField zeroField := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Four cells around `(1/2, 1/2)`: `(1,0,0)`, `(2,2,1)`, `(2,2,2)`, `(2,1,2)`. Not a tiling; the
east and north sides of `(1,0,0)` each meet one cell of half its side, along half their
length. -/
def loopCells : List Cell := [⟨1, 0, 0⟩, ⟨2, 2, 1⟩, ⟨2, 2, 2⟩, ⟨2, 1, 2⟩]

/-- Flow around the loop, with normals of magnitude `1/2` on the slots of `(1,0,0)` it crosses
and `1` on the fine slots. -/
def loopFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1 / 2), ((⟨1, 0, 0⟩, .north), -1 / 2),
   ((⟨2, 2, 1⟩, .west), 1), ((⟨2, 2, 1⟩, .north), 1),
   ((⟨2, 2, 2⟩, .south), 1), ((⟨2, 2, 2⟩, .west), -1),
   ((⟨2, 1, 2⟩, .east), -1), ((⟨2, 1, 2⟩, .south), -1)]

/-- Zero potentials and trace `-1/40` on both slots of the interface of `(1,0,0)` and
`(2,2,1)`. -/
def loopDual : Dual where
  potential _ := 0
  trace := table [((⟨1, 0, 0⟩, .east), -1 / 40), ((⟨2, 2, 1⟩, .west), -1 / 40)]

/-- Control: without `Incidence.Covers` the hanging-sum bound fails. On `loopCells`, for
`u = loopFlow`, `v = q = zeroField` and `loopDual`, every other hypothesis of
`energy_sub_gap_le_of_hangingSum` holds, and `energy u - gap u = 1/6 - 157/960 = 1/320` exceeds
`energy v = 0`. `loopFlow` is not strongly tied, so the strong bound does not apply. -/
theorem covers_control :
    loopCells.Nodup ∧ ¬ (squareIncidence 2).Covers loopCells.toFinset ∧
      HangingSumDual 2 loopCells loopDual ∧ HangingSum 2 loopCells loopFlow ∧
      HangingSum 2 loopCells zeroField ∧ SameData 2 loopCells loopFlow zeroField ∧
      ¬ Strong 2 loopCells loopFlow ∧
      energy loopCells loopFlow zeroField = 1 / 6 ∧
      gap 2 loopCells loopFlow zeroField loopDual = 157 / 960 ∧
      energy loopCells zeroField zeroField = 0 ∧
      energy loopCells loopFlow zeroField - gap 2 loopCells loopFlow zeroField loopDual =
        1 / 320 ∧
      ¬ energy loopCells loopFlow zeroField - gap 2 loopCells loopFlow zeroField loopDual ≤
        energy loopCells zeroField zeroField := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `Weak` and `HangingSum` -/

/-- Both `Weak` and `HangingSum` hold for the weakly tied target of `WeakCharts` on
`diagonalMesh` and for the split on `sevenMesh`, two balanced tilings. -/
theorem weak_hangingSum_witnesses :
    Weak 2 diagonalMesh weakTarget ∧ HangingSum 2 diagonalMesh weakTarget ∧
      Weak 2 sevenMesh (split .east ⟨1, 1, 0⟩) ∧
      HangingSum 2 sevenMesh (split .east ⟨1, 1, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The south-east quarter as a column of four level-three cells next to `(1,0,0)`, a second
such column and two level-two cells. -/
def levelJumpMesh : List Cell :=
  [⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨3, 4, 0⟩, ⟨3, 4, 1⟩, ⟨3, 4, 2⟩, ⟨3, 4, 3⟩,
    ⟨3, 5, 0⟩, ⟨3, 5, 1⟩, ⟨3, 5, 2⟩, ⟨3, 5, 3⟩, ⟨2, 3, 0⟩, ⟨2, 3, 1⟩]

/-- Normal `1` on the east side of `(1,0,0)` and `1/2` on the four fine slots facing it. -/
def levelJumpFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1), ((⟨3, 4, 0⟩, .west), 1 / 2), ((⟨3, 4, 1⟩, .west), 1 / 2),
   ((⟨3, 4, 2⟩, .west), 1 / 2), ((⟨3, 4, 3⟩, .west), 1 / 2)]

/-- Control: on a tiling with a level jump of two, which is not balanced, `levelJumpFlow` is
`Weak` (`2 * 1 = 4 * (1/2)`) but not `HangingSum` (`(1/2) * 1 ≠ 4 * (1/8) * (1/2)`). -/
theorem weak_ne_hangingSum_of_level_jump :
    Tiles 3 levelJumpMesh ∧ ¬ Balanced 3 levelJumpMesh ∧ Weak 3 levelJumpMesh levelJumpFlow ∧
      ¬ HangingSum 3 levelJumpMesh levelJumpFlow := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Navier.HangingFaceFlux.Quadtree.DualGap
