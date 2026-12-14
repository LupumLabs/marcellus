import Navier.GroundedPotential.Model
import Navier.GroundedPotentialSource.Kernel

/-! The source row arithmetic gives the original graph equations when its
terms are assembled from the actual neighbour and opening inventory. -/

namespace Navier.GroundedPotentialSource

open Aeneas Aeneas.Std Result
open Navier.GroundedPotential (Graph Face)
open NavierGroundedPotentialSource.grounded_potential.row_words

namespace RowEncoding

def neighborTerm : Face → RowColumn → U64
  | .xMin => RowColumn.x_min
  | .xMax => RowColumn.x_max
  | .yMin => RowColumn.y_min
  | .yMax => RowColumn.y_max
  | .zMin => RowColumn.z_min
  | .zMax => RowColumn.z_max

def neighborCount {Cell : Type*} (graph : Graph Cell) (p : Cell) (face : Face) : Nat :=
  if (graph.neighbor p face).isSome then 1 else 0

def outletWeight {Cell : Type*} (graph : Graph Cell) (p : Cell) : Nat :=
  if graph.outlet p then 2 else 0

def neighborNumerator {Cell : Type*} (graph : Graph Cell) (num : Cell → Nat)
    (p : Cell) (face : Face) : Nat :=
  (graph.neighbor p face).elim 0 num

end RowEncoding

open RowEncoding (neighborTerm neighborCount outletWeight neighborNumerator)

/-- Identifies all decoded terms with the graph row, including one term per
actual neighbour and the coefficient two at a real outlet. -/
structure RowEncoding {Cell : Type*} (graph : Graph Cell) (num : Cell → Nat)
    (den : Nat) (p : Cell) where
  diagonal : U8
  low : RowColumn
  midLow : RowColumn
  midHigh : RowColumn
  high : RowColumn
  diagonal_eq : diagonal.val = Face.sum (neighborCount graph p) + outletWeight graph p
  center_eq : decode RowColumn.center low midLow midHigh high = num p
  source_eq : decode RowColumn.inlet low midLow midHigh high = graph.source den p
  neighbor_eq : ∀ face, decode (neighborTerm face) low midLow midHigh high =
    neighborNumerator graph num p face

def RowEncoding.Accepted {Cell : Type*} {graph : Graph Cell} {num : Cell → Nat}
    {den : Nat} {p : Cell} (encoding : RowEncoding graph num den p) : Prop :=
  row_is_balanced encoding.diagonal encoding.low encoding.midLow encoding.midHigh encoding.high =
    ok true

private theorem difference_eq {Cell : Type*} (graph : Graph Cell) (num : Cell → Nat)
    (p : Cell) (face : Face) :
    graph.difference (fun q => (num q : ℤ)) p face =
      (neighborCount graph p face : ℤ) * (num p : ℤ) - (neighborNumerator graph num p face : ℤ) := by
  cases h : graph.neighbor p face <;> simp [Graph.difference, neighborNumerator, neighborCount, h]

private theorem ground_eq {Cell : Type*} (graph : Graph Cell) (num : Cell → Nat) (p : Cell) :
    graph.ground (fun q => (num q : ℤ)) p = (outletWeight graph p : ℤ) * (num p : ℤ) := by
  cases h : graph.outlet p <;> simp [Graph.ground, outletWeight, h]

private theorem row_eq {Cell : Type*} (graph : Graph Cell) (num : Cell → Nat) (p : Cell) :
    graph.row (fun q => (num q : ℤ)) p =
      ((Face.sum (neighborCount graph p) + outletWeight graph p : Nat) : ℤ) * (num p : ℤ) -
        ((Face.sum (neighborNumerator graph num p) : Nat) : ℤ) := by
  simp only [Graph.row, Face.sum, difference_eq, ground_eq, Nat.cast_add]
  ring

theorem RowEncoding.integer_row {Cell : Type*} {graph : Graph Cell} {num : Cell → Nat}
    {den : Nat} {p : Cell} (encoding : RowEncoding graph num den p)
    (accepted : encoding.Accepted) :
    graph.row (fun q => (num q : ℤ)) p = graph.source (den : ℤ) p := by
  have terms := (row_is_balanced_iff encoding.diagonal encoding.low encoding.midLow
    encoding.midHigh encoding.high).mp accepted
  have neighbors : Face.sum (fun face =>
      decode (neighborTerm face) encoding.low encoding.midLow encoding.midHigh encoding.high) =
      Face.sum (neighborNumerator graph num p) := by
    apply congrArg Face.sum
    funext face
    exact encoding.neighbor_eq face
  have nat_row : (Face.sum (neighborCount graph p) + outletWeight graph p) * num p =
      graph.source den p + Face.sum (neighborNumerator graph num p) := by
    rw [← encoding.diagonal_eq, ← encoding.center_eq, ← encoding.source_eq, ← neighbors]
    simpa only [rowEquation, Face.sum, neighborTerm, Nat.add_assoc] using terms
  have int_row :
      ((Face.sum (neighborCount graph p) + outletWeight graph p : Nat) : ℤ) * (num p : ℤ) =
        ((graph.source den p : Nat) : ℤ) + ((Face.sum (neighborNumerator graph num p) : Nat) : ℤ) := by
    exact_mod_cast nat_row
  rw [row_eq, int_row, add_sub_cancel_right]
  cases h : graph.inlet p <;> simp [Graph.source, h]

theorem solve_of_accepted_rows {Cell : Type*} {graph : Graph Cell} {num : Cell → Nat}
    {den : Nat} (positive : 0 < den) (rows : ∀ p, RowEncoding graph num den p)
    (accepted : ∀ p, (rows p).Accepted) :
    graph.Solution (fun p => (num p : ℝ) / (den : ℝ)) := by
  simpa only [Int.cast_natCast] using graph.solve_of_integer_rows
    (fun p => (num p : ℤ)) (den : ℤ) (by exact_mod_cast Nat.ne_of_gt positive)
    (fun p => (rows p).integer_row (accepted p))

/-- Accepted assembled rows recover the unique forced field on a finite graph
whose active cells can all reach an outlet. -/
theorem unique_of_accepted_rows {Cell : Type*} [Finite Cell] {graph : Graph Cell}
    {num : Cell → Nat} {den : Nat} (positive : 0 < den)
    (rows : ∀ p, RowEncoding graph num den p) (accepted : ∀ p, (rows p).Accepted)
    (reachable : graph.OutletReachable) {u : Cell → ℝ} (solved : graph.Solution u) :
    (fun p => (num p : ℝ) / (den : ℝ)) = u :=
  graph.unique reachable (solve_of_accepted_rows positive rows accepted) solved

end Navier.GroundedPotentialSource
