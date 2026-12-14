import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Original grounded rows and a maximum principle for finite outlet-reachable graphs. -/

namespace Navier.GroundedPotential

inductive Face where
  | xMin | xMax | yMin | yMax | zMin | zMax
  deriving DecidableEq, Repr

def Face.sum [Add R] (value : Face → R) : R :=
  value .xMin + value .xMax + value .yMin + value .yMax + value .zMin + value .zMax

structure Graph (Cell : Type*) where
  neighbor : Cell → Face → Option Cell
  inlet : Cell → Bool
  outlet : Cell → Bool

namespace Graph

variable {Cell : Type*} (graph : Graph Cell)

def Edge (p q : Cell) : Prop := ∃ face, graph.neighbor p face = some q

def OutletReachable : Prop :=
  ∀ p, ∃ q, graph.outlet q = true ∧ Relation.ReflTransGen graph.Edge p q

def difference [Sub R] [Zero R] (u : Cell → R) (p : Cell) (face : Face) : R :=
  match graph.neighbor p face with
  | some q => u p - u q
  | none => 0

def ground [Ring R] (u : Cell → R) (p : Cell) : R :=
  if graph.outlet p then 2 * u p else 0

def source [Zero R] (inletRate : R) (p : Cell) : R :=
  if graph.inlet p then inletRate else 0

def row [Ring R] (u : Cell → R) (p : Cell) : R :=
  Face.sum (graph.difference u p) + graph.ground u p

/-- For a voxel graph, the appropriate exterior axial face carries the boundary term. -/
def outward [Ring R] (inletRate : R) (u : Cell → R) (p : Cell) (face : Face) : R :=
  graph.difference u p face + match face with
  | .xMin => -graph.source inletRate p
  | .xMax => graph.ground u p
  | _ => 0

theorem sum_outward [Ring R] (inletRate : R) (u : Cell → R) (p : Cell) :
    Face.sum (graph.outward inletRate u p) = graph.row u p - graph.source inletRate p := by
  simp only [outward, row, Face.sum, add_zero, sub_eq_add_neg]
  abel

def Solution (u : Cell → ℝ) : Prop := ∀ p, graph.row u p = graph.source 1 p

private theorem difference_div (u : Cell → ℤ) (denominator : ℤ) (p : Cell) (face : Face) :
    graph.difference (fun q => (u q : ℝ) / denominator) p face =
      (graph.difference (R := ℤ) u p face : ℝ) / denominator := by
  unfold difference
  cases graph.neighbor p face <;> simp [sub_div]

private theorem ground_div (u : Cell → ℤ) (denominator : ℤ) (p : Cell) :
    graph.ground (fun q => (u q : ℝ) / denominator) p =
      (graph.ground (R := ℤ) u p : ℝ) / denominator := by
  unfold ground
  split <;> simp [mul_div_assoc]

private theorem source_div (denominator : ℤ) (nonzero : denominator ≠ 0) (p : Cell) :
    (graph.source (R := ℤ) denominator p : ℝ) / denominator = graph.source 1 p := by
  unfold source
  split <;> simp [nonzero]

theorem solve_of_integer_rows (u : Cell → ℤ) (denominator : ℤ) (nonzero : denominator ≠ 0)
    (rows : ∀ p, graph.row u p = graph.source denominator p) :
    graph.Solution (fun p => (u p : ℝ) / denominator) := by
  intro p
  have scaled : graph.row (fun q => (u q : ℝ) / denominator) p =
      (graph.row (R := ℤ) u p : ℝ) / denominator := by
    simp only [row, Face.sum, difference_div, ground_div, Int.cast_add, add_div]
  rw [scaled, rows p, graph.source_div denominator nonzero p]

theorem outward_of_integer_div (u : Cell → ℤ) (denominator : ℤ) (nonzero : denominator ≠ 0)
    (p : Cell) (face : Face) :
    graph.outward 1 (fun q => (u q : ℝ) / denominator) p face =
      (graph.outward (R := ℤ) denominator u p face : ℝ) / denominator := by
  simp only [outward, difference_div, Int.cast_add, add_div]
  cases face <;> simp [neg_div, graph.source_div denominator nonzero, graph.ground_div]

private theorem difference_sub (u v : Cell → ℝ) (p : Cell) (face : Face) :
    graph.difference (fun q => u q - v q) p face =
      graph.difference u p face - graph.difference v p face := by
  unfold difference
  cases graph.neighbor p face with
  | none => simp
  | some q =>
    change (u p - v p) - (u q - v q) = (u p - u q) - (v p - v q)
    abel

private theorem row_sub (u v : Cell → ℝ) (p : Cell) :
    graph.row (fun q => u q - v q) p = graph.row u p - graph.row v p := by
  simp only [row, Face.sum, difference_sub]
  unfold ground
  cases graph.outlet p <;> simp <;> linarith

private theorem difference_nonnegative_at_maximum (w : Cell → ℝ) {p : Cell}
    (maximal : ∀ r, w r ≤ w p) (face : Face) : 0 ≤ graph.difference w p face := by
  unfold difference
  cases graph.neighbor p face with
  | none => exact le_rfl
  | some r => exact sub_nonneg.mpr (maximal r)

private theorem edge_preserves_positive_maximum (w : Cell → ℝ)
    (rows : ∀ p, graph.row w p ≤ 0) {p q : Cell}
    (positive : 0 < w p) (maximal : ∀ r, w r ≤ w p) (edge : graph.Edge p q) :
    w q = w p := by
  have differences := graph.difference_nonnegative_at_maximum w maximal
  have g : 0 ≤ graph.ground w p := by
    unfold ground
    split <;> linarith
  have sum := rows p
  simp only [row, Face.sum] at sum
  have zero (face : Face) : graph.difference w p face = 0 := by
    cases face <;>
      linarith [differences .xMin, differences .xMax, differences .yMin,
        differences .yMax, differences .zMin, differences .zMax]
  obtain ⟨face, found⟩ := edge
  have faceZero := zero face
  simp only [difference, found] at faceZero
  linarith

private theorem nonpositive_of_rows_nonpositive [Finite Cell] (connected : graph.OutletReachable)
    (w : Cell → ℝ) (rows : ∀ p, graph.row w p ≤ 0) (p : Cell) : w p ≤ 0 := by
  classical
  letI := Fintype.ofFinite Cell
  by_contra! positive
  obtain ⟨m, _, greatest⟩ := Finset.exists_max_image Finset.univ w ⟨p, Finset.mem_univ p⟩
  have maximal (q : Cell) : w q ≤ w m := greatest q (Finset.mem_univ q)
  have peak : 0 < w m := positive.trans_le (maximal p)
  have preserved (q : Cell) (path : Relation.ReflTransGen graph.Edge m q) : w q = w m := by
    induction path with
    | refl => rfl
    | @tail r s _ edge ih =>
      rw [← ih]
      exact graph.edge_preserves_positive_maximum w rows (ih ▸ peak)
        (fun t => ih ▸ maximal t) edge
  obtain ⟨q, atOutlet, path⟩ := connected m
  have same := preserved q path
  have qPositive : 0 < w q := same ▸ peak
  have qMaximal (r : Cell) : w r ≤ w q := same ▸ maximal r
  have differences := graph.difference_nonnegative_at_maximum w qMaximal
  have sum := rows q
  simp only [row, Face.sum, ground, atOutlet, if_true] at sum
  linarith [differences .xMin, differences .xMax, differences .yMin,
    differences .yMax, differences .zMin, differences .zMax]

private theorem row_zero (p : Cell) : graph.row (fun _ => (0 : ℝ)) p = 0 := by
  have differenceZero (face : Face) : graph.difference (fun _ => (0 : ℝ)) p face = 0 := by
    unfold difference
    cases graph.neighbor p face <;> simp
  simp [row, Face.sum, differenceZero, ground]

/-- The unit inlet forcing and ground make the potential nonnegative. -/
theorem solution_nonnegative [Finite Cell] (connected : graph.OutletReachable)
    {u : Cell → ℝ} (solved : graph.Solution u) (p : Cell) : 0 ≤ u p := by
  apply neg_nonpos.mp
  apply graph.nonpositive_of_rows_nonpositive connected (fun q => -u q) _ p
  intro q
  have negated := graph.row_sub (fun _ => 0) u q
  simp only [zero_sub, row_zero, solved q] at negated
  rw [negated]
  unfold source
  split <;> norm_num

/-- Outlet reachability suffices for uniqueness, even without an energy or symmetry premise. -/
theorem unique [Finite Cell] (connected : graph.OutletReachable)
    {u v : Cell → ℝ} (solvedU : graph.Solution u) (solvedV : graph.Solution v) : u = v := by
  funext p
  have upper : u p - v p ≤ 0 := graph.nonpositive_of_rows_nonpositive connected (fun q => u q - v q)
    (fun q => by rw [row_sub, solvedU q, solvedV q, sub_self]) p
  have lower : v p - u p ≤ 0 := graph.nonpositive_of_rows_nonpositive connected (fun q => v q - u q)
    (fun q => by rw [row_sub, solvedV q, solvedU q, sub_self]) p
  linarith

/-- A grounded component with no inlet can have identically zero potential. -/
theorem zero_solution_without_inlet :
    ∃ g : Graph Unit, g.OutletReachable ∧ (∀ p, g.inlet p = false) ∧ g.Solution (fun _ => 0) := by
  let g : Graph Unit := ⟨fun _ _ => none, fun _ => false, fun _ => true⟩
  refine ⟨g, fun p => ⟨p, rfl, .refl⟩, fun _ => rfl, ?_⟩
  intro p
  simp [g, row, difference, ground, source, Face.sum]

end Graph
end Navier.GroundedPotential
