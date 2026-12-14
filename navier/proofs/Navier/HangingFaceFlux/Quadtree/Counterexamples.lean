import Navier.HangingFaceFlux.Quadtree.Charts
import Navier.HangingFaceFlux.Quadtree.Remesh
import Navier.HangingFaceFlux.Quadtree.Conservation
import Navier.HangingFaceFlux.Quadtree.IntervalCover

/-! Exact counterexamples to tempting composition shortcuts, and controls for dropped hypotheses.
Each mesh witness is an explicit cell list whose tiling and balance are proved in this module.
Three controls are deliberately not valid meshes: `fiveChartCells` exceeds its resolution,
`repeatedMesh` repeats a leaf, and `stackedCells` overlaps. Finite facts are closed by kernel
evaluation. The weak-repair and chartwise-optimality witnesses also apply the general
minimization theorems; geometric coverage on the witness meshes is derived from decided facts by
`covers_geometric_of_separated`. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

def zeroField : Field := fun _ _ => 0

/-! ## H1′ -/

/-- Unit square, level one, with the south-east quarter refined. -/
def sevenMesh : List Cell := [⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩] ++ Cell.children ⟨1, 1, 0⟩

/-- Flow from the south-west quarter into the refined quarter, zero on the boundary. -/
def sevenFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1),
   ((⟨2, 2, 0⟩, .west), 1), ((⟨2, 2, 0⟩, .east), 1 / 2),
   ((⟨2, 2, 1⟩, .west), 1), ((⟨2, 2, 1⟩, .east), 1 / 2),
   ((⟨2, 3, 0⟩, .west), 1 / 2), ((⟨2, 3, 1⟩, .west), 1 / 2)]

/-- Kills: summing cell divergences certifies conservation. With hanging faces only the
area-weighted sum vanishes, as `amount_rates_sum_eq_boundary` predicts; the unweighted
divergences `2, -2, -2, -2, -2` sum to `-6`. -/
theorem unweighted_source_sum_ne_zero :
    Tiles 2 sevenMesh ∧ Balanced 2 sevenMesh ∧ Strong 2 sevenMesh sevenFlow ∧
      (∀ K ∈ sevenMesh, ∀ s, Boundary 2 sevenMesh K s → sevenFlow K s = 0) ∧
      (squareIncidence 2).FluxTied sevenMesh.toFinset sevenFlow ∧
      (squareIncidence 2).LevelTied sevenMesh.toFinset sevenFlow ∧
      (sevenMesh.map (rate sevenFlow)).sum = 0 ∧ (sevenMesh.map (div sevenFlow)).sum = -6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## H2 -/

/-- The far upper child of the north-east quarter is refined once more. -/
def unchartedMesh : List Cell :=
  [⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 2, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 2⟩,
    ⟨3, 6, 6⟩, ⟨3, 6, 7⟩, ⟨3, 7, 6⟩, ⟨3, 7, 7⟩]

/-- Kills: every hanging face of a balanced quadtree sits in a five-cell chart. Here the east
face of `(1,0,1)` hangs, but no chart covers it, so its tie is checked by no chart. -/
theorem exists_uncharted_hanging_face :
    Tiles 3 unchartedMesh ∧ Balanced 3 unchartedMesh ∧
      HangingFace 3 unchartedMesh ⟨1, 0, 1⟩ .east ∧ ¬ Chart unchartedMesh ⟨1, 0, 1⟩ .east ∧
      HangingFace 3 unchartedMesh ⟨1, 1, 0⟩ .north ∧ ¬ Chart unchartedMesh ⟨1, 1, 0⟩ .north ∧
      charts unchartedMesh = [(⟨2, 2, 3⟩, .east), (⟨2, 3, 2⟩, .north)] := by
  decide +kernel

/-! ## H3 and H4 -/

/-- South-west and north-east quarters coarse, the other two refined. -/
def crossMesh : List Cell :=
  [⟨1, 0, 0⟩, ⟨1, 1, 1⟩] ++ Cell.children ⟨1, 1, 0⟩ ++ Cell.children ⟨1, 0, 1⟩

def unitFlow : Field := fun _ s => match s with | .west => 1 | .east => 1 | _ => 0

/-- Kills: the global mismatch is the sum of the chart mismatches. Every leaf lies in two
charts, so the chart sum is twice the global mismatch. -/
theorem chart_mismatch_sum_ne_global :
    Tiles 2 crossMesh ∧ Balanced 2 crossMesh ∧ Strong 2 crossMesh unitFlow ∧
      (charts crossMesh).length = 4 ∧ energy crossMesh unitFlow zeroField = 1 ∧
      chartEnergySum crossMesh unitFlow zeroField = 2 := by
  decide +kernel

/-- Uniform level two with one square refined. -/
def isolatedMesh : List Cell :=
  ((List.range 4).flatMap fun i => (List.range 4).map fun j => (⟨2, i, j⟩ : Cell)).filter
    (· ≠ ⟨2, 1, 1⟩) ++ Cell.children ⟨2, 1, 1⟩

/-- The bound of `chart_multiplicity_le_four` is attained. -/
theorem chart_multiplicity_four_attained :
    Tiles 3 isolatedMesh ∧ Balanced 3 isolatedMesh ∧ multiplicity isolatedMesh ⟨3, 2, 2⟩ = 4 := by
  decide +kernel

/-- Cells at unit spacing: `(1,0,1)`, the children of `(1,1,1)`, and the children of the four
level-two neighbours of `(2,2,2)`. -/
def fiveChartCells : List Cell :=
  [⟨1, 0, 1⟩] ++ Cell.children ⟨1, 1, 1⟩ ++
    [⟨2, 1, 2⟩, ⟨2, 3, 2⟩, ⟨2, 2, 1⟩, ⟨2, 2, 3⟩].flatMap Cell.children

/-- Kills: `Separated` alone bounds the multiplicity. At resolution `0` every cell has width one,
so cells with distinct indices are separated whatever their levels, and `(2,2,2)` lies in five
charts; `chart_multiplicity_le_four` needs every level at most the resolution. -/
theorem chart_multiplicity_five_without_level_bound :
    Separated 0 fiveChartCells ∧ ¬ (∀ c ∈ fiveChartCells, c.l ≤ 0) ∧
      multiplicity fiveChartCells ⟨2, 2, 2⟩ = 5 := by
  decide +kernel

/-- The south-west coarse leaf of `sevenMesh` repeated five times. -/
def repeatedMesh : List Cell := List.replicate 5 ⟨1, 0, 0⟩ ++ sevenMesh.tail

/-- Control for repeated leaves. `Separated` and the level bound allow them, and the raw chart
keys then repeat the south-west chart five times. `charts` keeps each chart once, so the chart
sum is unchanged, while `energy` counts the repeats. Chart order follows the last occurrence: a
repeated first leaf reverses the two chart keys. `Balanced` is insensitive to repeats, and
`Tiles` excludes them (`tiles_nodup`). -/
theorem repeated_leaf_control :
    Separated 2 repeatedMesh ∧ (∀ c ∈ repeatedMesh, c.l ≤ 2) ∧ ¬ repeatedMesh.Nodup ∧
      ¬ Tiles 2 repeatedMesh ∧
      (repeatedMesh.flatMap fun K =>
        (allSides.filter fun s => decide (Chart repeatedMesh K s)).map (K, ·)).length = 6 ∧
      (charts repeatedMesh).length = 2 ∧
      charts sevenMesh = [(⟨1, 0, 0⟩, .east), (⟨1, 1, 1⟩, .south)] ∧
      charts (sevenMesh ++ [⟨1, 0, 0⟩]) = [(⟨1, 1, 1⟩, .south), (⟨1, 0, 0⟩, .east)] ∧
      chartEnergySum repeatedMesh unitFlow zeroField = chartEnergySum sevenMesh unitFlow zeroField ∧
      energy repeatedMesh unitFlow zeroField = 2 ∧ energy sevenMesh unitFlow zeroField = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## H5 -/

/-- Kills: refining any leaf of a balanced quadtree keeps it balanced. -/
theorem refine_breaks_balance :
    Tiles 2 sevenMesh ∧ Balanced 3 sevenMesh ∧ ¬ Balanced 3 (refine sevenMesh ⟨2, 2, 0⟩) := by
  decide +kernel

def thirteenMesh : List Cell :=
  [⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 0, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩,
    ⟨2, 3, 3⟩, ⟨3, 4, 6⟩, ⟨3, 4, 7⟩, ⟨3, 5, 6⟩, ⟨3, 5, 7⟩]

/-- Kills: a complete sibling quadruple of leaves can always be coarsened. -/
theorem coarsen_breaks_balance :
    Tiles 3 thirteenMesh ∧ Balanced 3 thirteenMesh ∧
      (∀ c ∈ Cell.children ⟨1, 0, 1⟩, c ∈ thirteenMesh) ∧
      ¬ Balanced 3 (coarsen thirteenMesh ⟨1, 0, 1⟩) := by
  decide +kernel

/-! ## H6′ -/

/-- Unit square, level one, with the north-east quarter refined. -/
def northEastMesh : List Cell := [⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩] ++ Cell.children ⟨1, 1, 1⟩

def splitTarget : Field := table [((⟨2, 2, 2⟩, .north), 1)]

/-- Positive definite Gram matrices of circulation and split for both charts. -/
theorem weak_chart_repairs_gram :
    0 < inner northEastMesh (circ ⟨1, 1, 1⟩) (circ ⟨1, 1, 1⟩) ∧
      (∀ s ∈ [Side.east, Side.north],
        0 < inner northEastMesh (circ ⟨1, 1, 1⟩) (circ ⟨1, 1, 1⟩) *
            inner northEastMesh (split s ⟨1, 1, 1⟩) (split s ⟨1, 1, 1⟩) -
          inner northEastMesh (circ ⟨1, 1, 1⟩) (split s ⟨1, 1, 1⟩) *
            inner northEastMesh (circ ⟨1, 1, 1⟩) (split s ⟨1, 1, 1⟩)) := by
  decide +kernel

/-- Every input of every step is weakly tied in the chart it is repaired in. -/
theorem weak_chart_repairs_tied :
    WeakTied ⟨1, 0, 1⟩ .east ⟨1, 1, 1⟩ zeroField ∧ WeakTied ⟨1, 1, 0⟩ .north ⟨1, 1, 1⟩ zeroField ∧
      WeakTied ⟨1, 1, 0⟩ .north ⟨1, 1, 1⟩
        (weakRepair northEastMesh splitTarget .east ⟨1, 1, 1⟩ zeroField) ∧
      WeakTied ⟨1, 0, 1⟩ .east ⟨1, 1, 1⟩
        (weakRepair northEastMesh splitTarget .north ⟨1, 1, 1⟩ zeroField) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    decide +kernel

/-- Kills: frozen weak-space repairs on two hanging faces of one quadruple commute. The mesh is a
balanced tiling. Each of the four steps, the last included, is a feasible exact minimizer
(`weakRepair_isMinimizer`); the two orders end with mismatches `19123/1429968` and
`9683/714984`. -/
theorem weak_chart_repairs_do_not_commute :
    let RW := weakRepair northEastMesh splitTarget .east ⟨1, 1, 1⟩
    let RN := weakRepair northEastMesh splitTarget .north ⟨1, 1, 1⟩
    Tiles 2 northEastMesh ∧ Balanced 2 northEastMesh ∧
      Chart northEastMesh ⟨1, 0, 1⟩ .east ∧ Chart northEastMesh ⟨1, 1, 0⟩ .north ∧
      WeakMinimizer northEastMesh splitTarget ⟨1, 0, 1⟩ .east ⟨1, 1, 1⟩ zeroField (RW zeroField) ∧
      WeakMinimizer northEastMesh splitTarget ⟨1, 1, 0⟩ .north ⟨1, 1, 1⟩ (RW zeroField)
        (RN (RW zeroField)) ∧
      WeakMinimizer northEastMesh splitTarget ⟨1, 1, 0⟩ .north ⟨1, 1, 1⟩ zeroField (RN zeroField) ∧
      WeakMinimizer northEastMesh splitTarget ⟨1, 0, 1⟩ .east ⟨1, 1, 1⟩ (RN zeroField)
        (RW (RN zeroField)) ∧
      energy northEastMesh (RN (RW zeroField)) splitTarget = 19123 / 1429968 ∧
      energy northEastMesh (RW (RN zeroField)) splitTarget = 9683 / 714984 := by
  intro RW RN
  obtain ⟨ha, hd⟩ := weak_chart_repairs_gram
  have hdE := hd .east (by simp)
  have hdN := hd .north (by simp)
  obtain ⟨t0, t1, t2, t3⟩ := weak_chart_repairs_tied
  have bE : (⟨1, 0, 1⟩ : Cell).across .east = some ⟨1, 1, 1⟩ := by decide
  have bN : (⟨1, 1, 0⟩ : Cell).across .north = some ⟨1, 1, 1⟩ := by decide
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    weakRepair_isMinimizer bE ha hdE t0,
    weakRepair_isMinimizer bN ha hdN t2, weakRepair_isMinimizer bN ha hdN t1,
    weakRepair_isMinimizer bE ha hdE t3, by decide +kernel, by decide +kernel⟩

/-! ## H7 -/

/-- North-west and south-east quarters coarse, north-east and south-west refined. -/
def diagonalMesh : List Cell :=
  [⟨1, 0, 1⟩, ⟨1, 1, 0⟩] ++ Cell.children ⟨1, 1, 1⟩ ++ Cell.children ⟨1, 0, 0⟩

/-- A divergence-free field with zero boundary normals, orthogonal to both circulations. -/
def centreTarget : Field := table
  [((⟨1, 0, 1⟩, .east), -2), ((⟨1, 0, 1⟩, .south), -2), ((⟨1, 1, 0⟩, .west), 2),
   ((⟨1, 1, 0⟩, .north), 2),
   ((⟨2, 0, 0⟩, .east), 1), ((⟨2, 0, 0⟩, .north), -1),
   ((⟨2, 0, 1⟩, .east), 1), ((⟨2, 0, 1⟩, .south), -1), ((⟨2, 0, 1⟩, .north), -2),
   ((⟨2, 1, 0⟩, .west), 1), ((⟨2, 1, 0⟩, .east), 2), ((⟨2, 1, 0⟩, .north), -1),
   ((⟨2, 1, 1⟩, .west), 1), ((⟨2, 1, 1⟩, .east), 2), ((⟨2, 1, 1⟩, .south), -1),
   ((⟨2, 1, 1⟩, .north), -2),
   ((⟨2, 2, 2⟩, .west), -2), ((⟨2, 2, 2⟩, .east), -1), ((⟨2, 2, 2⟩, .south), 2),
   ((⟨2, 2, 2⟩, .north), 1),
   ((⟨2, 2, 3⟩, .west), -2), ((⟨2, 2, 3⟩, .east), -1), ((⟨2, 2, 3⟩, .south), 1),
   ((⟨2, 3, 2⟩, .west), -1), ((⟨2, 3, 2⟩, .south), 2), ((⟨2, 3, 2⟩, .north), 1),
   ((⟨2, 3, 3⟩, .west), -1), ((⟨2, 3, 3⟩, .south), 1)]

theorem diagonal_facts :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧
      (∀ A ∈ diagonalMesh, ∃ p ∈ charts diagonalMesh, A ∈ chartCells p.1 p.2) ∧
      Strong 2 diagonalMesh centreTarget ∧ SameData 2 diagonalMesh zeroField centreTarget ∧
      charts diagonalMesh = [(⟨1, 0, 1⟩, .east), (⟨1, 0, 1⟩, .south), (⟨1, 1, 0⟩, .west),
        (⟨1, 1, 0⟩, .north)] ∧
      inner diagonalMesh (zeroField - centreTarget) (circ ⟨1, 1, 1⟩) = 0 ∧
      inner diagonalMesh (zeroField - centreTarget) (circ ⟨1, 0, 0⟩) = 0 ∧
      energy diagonalMesh zeroField centreTarget = 8 / 3 ∧
      energy diagonalMesh centreTarget centreTarget = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem zero_strongTied (K : Cell) (s : Side) (B : Cell) : StrongTied K s B zeroField :=
  ⟨⟨by simp [zeroField], rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Kills: chartwise optimal implies globally optimal, for any finite factor. Every leaf lies in
a chart, the zero field is the exact frozen optimum of all four charts, yet the target itself
is admissible with the same data and has mismatch `0` against `8/3`. -/
theorem chartwise_optimal_not_global :
    Tiles 2 diagonalMesh ∧ Balanced 2 diagonalMesh ∧
      (∀ A ∈ diagonalMesh, ∃ p ∈ charts diagonalMesh, A ∈ chartCells p.1 p.2) ∧
      (∀ p ∈ charts diagonalMesh, ∀ B, p.1.across p.2 = some B →
        ∀ v, Competitor p.1 p.2 B zeroField v → StrongTied p.1 p.2 B v →
          energy diagonalMesh zeroField centreTarget ≤ energy diagonalMesh v centreTarget) ∧
      Strong 2 diagonalMesh centreTarget ∧ SameData 2 diagonalMesh zeroField centreTarget ∧
      energy diagonalMesh zeroField centreTarget = 8 / 3 ∧
      energy diagonalMesh centreTarget centreTarget = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, hc, i1, i2, e1, e2⟩ := diagonal_facts
  refine ⟨h1, h2, h3, ?_, h4, h5, e1, e2⟩
  intro p hp B hB v hcomp hv
  rw [hc] at hp
  have fix : ∀ B, inner diagonalMesh (zeroField - centreTarget) (circ B) = 0 →
      chartRepair diagonalMesh centreTarget B zeroField = zeroField := by
    intro B h
    unfold chartRepair
    rw [h, neg_zero, zero_div, zero_smul, add_zero]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    · have hB' := hB
      simp only [Cell.across] at hB'
      norm_num at hB'
      subst hB'
      have key := chartRepair_le (L := diagonalMesh) (q := centreTarget) hB (by decide)
        (zero_strongTied _ _ _) hcomp hv
      first | rwa [fix _ i1] at key | rwa [fix _ i2] at key

/-! ## H10 -/

/-- Coarse x-flow from the south-west quarter into the south-east quarter. -/
def coarseFlow : Field := table [((⟨1, 0, 0⟩, .east), 1), ((⟨1, 1, 0⟩, .west), 1)]

/-- The prolonged field of `prolong_flux` plus one unit across the lower internal face. -/
def fineFlow : Field := table
  [((⟨1, 0, 0⟩, .east), 1),
   ((⟨2, 2, 0⟩, .west), 1), ((⟨2, 2, 0⟩, .east), 3 / 2),
   ((⟨2, 3, 0⟩, .west), 3 / 2),
   ((⟨2, 2, 1⟩, .west), 1), ((⟨2, 2, 1⟩, .east), 1 / 2),
   ((⟨2, 3, 1⟩, .west), 1 / 2)]

def eights : Amounts := fun _ => 8

/-- Kills: the equal split commutes with transport. The child divergences are `2, -6, -2, -2`;
after one step of length `1/4` the children hold `63/32, 67/32, 65/32, 65/32` against `65/32`
each, while the coarsened amount still agrees. -/
theorem refine_transport_not_commute :
    Strong 2 sevenMesh fineFlow ∧
      ((Cell.children ⟨1, 1, 0⟩).map (div fineFlow)) = [2, -6, -2, -2] ∧
      ((Cell.children ⟨1, 1, 0⟩).map
          (transport fineFlow (1 / 4) (refineAmounts ⟨1, 1, 0⟩ eights))) =
        [63 / 32, 67 / 32, 65 / 32, 65 / 32] ∧
      ((Cell.children ⟨1, 1, 0⟩).map
          (refineAmounts ⟨1, 1, 0⟩ (transport coarseFlow (1 / 4) eights))) =
        [65 / 32, 65 / 32, 65 / 32, 65 / 32] ∧
      coarsenAmounts ⟨1, 1, 0⟩ (transport fineFlow (1 / 4) (refineAmounts ⟨1, 1, 0⟩ eights))
          ⟨1, 1, 0⟩ = transport coarseFlow (1 / 4) eights ⟨1, 1, 0⟩ := by
  decide +kernel


/-- On every witness mesh the overlap lengths of each interior side sum to its length
(`Incidence.Covers`) and the mesh is `Separated`, so distinct overlaps on a side are disjoint
(`side_overlaps_disjoint_of_separated`). Each mesh is also a tiling, proved with its witness. Both
facts are decided by kernel evaluation, independently of `covers_of_tiles` and
`separated_of_tiles`. -/
theorem squareIncidence_covers_witnesses :
    (squareIncidence 2).Covers sevenMesh.toFinset ∧ Separated 2 sevenMesh ∧
      (squareIncidence 3).Covers unchartedMesh.toFinset ∧ Separated 3 unchartedMesh ∧
      (squareIncidence 2).Covers crossMesh.toFinset ∧ Separated 2 crossMesh ∧
      (squareIncidence 3).Covers isolatedMesh.toFinset ∧ Separated 3 isolatedMesh ∧
      (squareIncidence 3).Covers thirteenMesh.toFinset ∧ Separated 3 thirteenMesh ∧
      (squareIncidence 2).Covers northEastMesh.toFinset ∧ Separated 2 northEastMesh ∧
      (squareIncidence 2).Covers diagonalMesh.toFinset ∧ Separated 2 diagonalMesh := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- On every witness mesh, on every side of a leaf that meets a leaf, every unit segment lies in
the run of a leaf meeting that side. Obtained by `covers_geometric_of_separated` from
`squareIncidence_covers_witnesses` and the level bound of the tilings proved with the witnesses,
not by evaluation. -/
theorem squareIncidence_coversGeometric_witnesses :
    CoversGeometric 2 sevenMesh.toFinset ∧ CoversGeometric 3 unchartedMesh.toFinset ∧
      CoversGeometric 2 crossMesh.toFinset ∧ CoversGeometric 3 isolatedMesh.toFinset ∧
      CoversGeometric 3 thirteenMesh.toFinset ∧ CoversGeometric 2 northEastMesh.toFinset ∧
      CoversGeometric 2 diagonalMesh.toFinset := by
  obtain ⟨c1, s1, c2, s2, c3, s3, c4, s4, c5, s5, c6, s6, c7, s7⟩ :=
    squareIncidence_covers_witnesses
  have lev {D : ℕ} {L : List Cell} (h : Tiles D L) : ∀ c ∈ L, c.l ≤ D := fun c hc => (h.1 c hc).1
  exact ⟨covers_geometric_of_separated s1 (lev unweighted_source_sum_ne_zero.1) c1,
    covers_geometric_of_separated s2 (lev exists_uncharted_hanging_face.1) c2,
    covers_geometric_of_separated s3 (lev chart_mismatch_sum_ne_global.1) c3,
    covers_geometric_of_separated s4 (lev chart_multiplicity_four_attained.1) c4,
    covers_geometric_of_separated s5 (lev coarsen_breaks_balance.1) c5,
    covers_geometric_of_separated s6 (lev weak_chart_repairs_do_not_commute.1) c6,
    covers_geometric_of_separated s7 (lev diagonal_facts.1) c7⟩

/-- Four overlapping cells: `(1,0,0)`, `(2,2,0)` and the two cells `(3,4,0)`, `(3,4,1)` inside it. -/
def stackedCells : List Cell := [⟨1, 0, 0⟩, ⟨2, 2, 0⟩, ⟨3, 4, 0⟩, ⟨3, 4, 1⟩]

/-- Control: `Incidence.Covers` is a length identity, not a covering. The east overlaps of
`(1,0,0)` sum to its side `1/2`, yet only two of its four unit segments of length `1/8`, a total
of `1/4`, meet a cell; the cells are not `Separated`. -/
theorem covers_is_length_sum_not_union :
    (squareIncidence 3).Covers stackedCells.toFinset ∧ ¬ Separated 3 stackedCells ∧
      (∑ M ∈ stackedCells.toFinset, if (squareIncidence 3).adj ⟨1, 0, 0⟩ .east M then
        (squareIncidence 3).ovl ⟨1, 0, 0⟩ .east M else 0) = 1 / 2 ∧
      ((List.range 4).filter fun y =>
        decide (∃ M ∈ stackedCells, SideAdj 3 ⟨1, 0, 0⟩ .east M ∧ Contains 3 M 4 y)).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Control: `CoversGeometric` fails on the stacked cells. -/
theorem stacked_not_coversGeometric : ¬ CoversGeometric 3 stackedCells.toFinset := by
  decide +kernel

end Navier.HangingFaceFlux.Quadtree
