import Navier.GroundedPotential.Model
import Mathlib.Tactic.Ring

/-! Exact elimination of an ordered path in the original grounded rows. -/

namespace Navier.TwoScaleCrossings

open GroundedPotential

/-- The complete original row data at one unforced, ungrounded path interior. -/
structure CorridorInterior {Cell : Type*} (graph : Graph Cell)
    (previous center next : Cell) where
  back : Face
  forward : Face
  distinct : back ≠ forward
  backShared : graph.neighbor center back = some previous
  forwardShared : graph.neighbor center forward = some next
  noOther : ∀ face, face ≠ back → face ≠ forward → graph.neighbor center face = none
  noInlet : graph.inlet center = false
  noOutlet : graph.outlet center = false

private theorem face_sum_remove (f : Face → ℝ) (omitted : Face) :
    Face.sum f = Face.sum (fun face => if face = omitted then 0 else f face) + f omitted := by
  cases omitted <;> simp [Face.sum] <;> ring

namespace CorridorInterior

variable {Cell : Type*} {graph : Graph Cell} {previous center next : Cell}

theorem row_eq (interior : CorridorInterior graph previous center next) (u : Cell → ℝ) :
    graph.row u center = (u center - u previous) + (u center - u next) := by
  let f := graph.difference u center
  let g := fun face => if face = interior.back then 0 else f face
  have remaining (face : Face) : (if face = interior.forward then 0 else g face) = 0 := by
    by_cases forward : face = interior.forward
    · simp [forward]
    by_cases back : face = interior.back
    · simp [back, g]
    simp [forward, back, g, f, Graph.difference, interior.noOther face back forward]
  have fBack : f interior.back = u center - u previous := by
    simp [f, Graph.difference, interior.backShared]
  have gForward : g interior.forward = u center - u next := by
    simp [g, interior.distinct.symm, f, Graph.difference, interior.forwardShared]
  change Face.sum f + graph.ground u center = _
  have zeroGround : graph.ground u center = 0 := by simp [Graph.ground, interior.noOutlet]
  rw [zeroGround, add_zero, face_sum_remove f interior.back]
  change Face.sum g + f interior.back = _
  rw [face_sum_remove g interior.forward, fBack, gForward]
  simp only [Face.sum, remaining, zero_add]
  ring

theorem balanced_iff (interior : CorridorInterior graph previous center next) (u : Cell → ℝ) :
    graph.row u center = graph.source 1 center ↔ u previous - u center = u center - u next := by
  have zeroSource : graph.source (1 : ℝ) center = 0 := by simp [Graph.source, interior.noInlet]
  rw [interior.row_eq u, zeroSource]
  constructor <;> intro h <;> linarith

end CorridorInterior

/-- A simple path with `n` interior vertices and `n+1` unit edges. -/
structure Corridor {Cell : Type*} (graph : Graph Cell) (n : ℕ) where
  cell : Fin (n + 2) → Cell
  simple : Function.Injective cell
  forward : Fin (n + 1) → Face
  back : Fin (n + 1) → Face
  forwardShared : ∀ i, graph.neighbor (cell i.castSucc) (forward i) = some (cell i.succ)
  backShared : ∀ i, graph.neighbor (cell i.succ) (back i) = some (cell i.castSucc)
  interior : ∀ i : Fin n, CorridorInterior graph
    (cell i.castSucc.castSucc) (cell i.castSucc.succ) (cell i.succ.succ)

namespace Corridor

variable {Cell : Type*} {graph : Graph Cell} {n : ℕ}

def start (path : Corridor graph n) : Cell := path.cell 0

def finish (path : Corridor graph n) : Cell := path.cell (Fin.last (n + 1))

noncomputable def current (path : Corridor graph n) (u : Cell → ℝ) : ℝ :=
  (u path.start - u path.finish) / ((n + 1 : ℕ) : ℝ)

theorem current_reversed (path : Corridor graph n) (u : Cell → ℝ) :
    (u path.finish - u path.start) / ((n + 1 : ℕ) : ℝ) = -path.current u := by
  rw [current, ← neg_div]
  congr 1
  ring

def edgeCurrent (path : Corridor graph n) (u : Cell → ℝ) (i : Fin (n + 1)) : ℝ :=
  u (path.cell i.castSucc) - u (path.cell i.succ)

def InteriorRows (path : Corridor graph n) (u : Cell → ℝ) : Prop :=
  ∀ i : Fin n, graph.row u (path.cell i.castSucc.succ) =
    graph.source 1 (path.cell i.castSucc.succ)

private theorem castSucc_succ (i : Fin n) : i.succ.castSucc = i.castSucc.succ :=
  Fin.ext rfl

theorem constant_edge_current (path : Corridor graph n) {u : Cell → ℝ}
    (rows : path.InteriorRows u) (i : Fin (n + 1)) :
    path.edgeCurrent u i = path.edgeCurrent u 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have eqn := ((path.interior j).balanced_iff u).mp (rows j)
    have same : path.edgeCurrent u j.castSucc = path.edgeCurrent u j.succ := by
      simpa only [edgeCurrent, castSucc_succ] using eqn
    exact same.symm.trans ih

private theorem value_of_first_current (path : Corridor graph n) {u : Cell → ℝ}
    (rows : path.InteriorRows u) (j : Fin (n + 2)) :
    u (path.cell j) = u path.start - (j.val : ℝ) * path.edgeCurrent u 0 := by
  induction j using Fin.induction with
  | zero => simp [start]
  | succ i ih =>
    have step := path.constant_edge_current rows i
    rw [edgeCurrent, ih] at step
    simp only [Fin.val_castSucc] at step
    rw [Fin.val_succ, Nat.cast_succ]
    linarith

/-- The original interior rows force the total endpoint drop to be length times current. -/
theorem length_mul_edge_current (path : Corridor graph n) {u : Cell → ℝ}
    (rows : path.InteriorRows u) (i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * path.edgeCurrent u i = u path.start - u path.finish := by
  have endpoint := path.value_of_first_current rows (Fin.last (n + 1))
  change u path.finish = u path.start - ((n + 1 : ℕ) : ℝ) * path.edgeCurrent u 0 at endpoint
  rw [path.constant_edge_current rows i]
  linarith

theorem edge_current_eq (path : Corridor graph n) {u : Cell → ℝ}
    (rows : path.InteriorRows u) (i : Fin (n + 1)) :
    path.edgeCurrent u i = path.current u := by
  have lengthNonzero : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply (eq_div_iff lengthNonzero).2
  rw [mul_comm]
  exact path.length_mul_edge_current rows i

/-- Every path value is fixed by its walk index and the two terminal values. -/
theorem values_eq_linear (path : Corridor graph n) {u : Cell → ℝ}
    (rows : path.InteriorRows u) (j : Fin (n + 2)) :
    u (path.cell j) = u path.start - (j.val : ℝ) * path.current u := by
  rw [← path.edge_current_eq rows 0]
  exact path.value_of_first_current rows j

/-- Conversely, the linear progression balances every original interior row. -/
theorem interior_rows_iff_linear (path : Corridor graph n) (u : Cell → ℝ) :
    path.InteriorRows u ↔
      ∀ j : Fin (n + 2), u (path.cell j) = u path.start - (j.val : ℝ) * path.current u := by
  refine ⟨path.values_eq_linear, fun values i => ((path.interior i).balanced_iff u).2 ?_⟩
  rw [values, values, values]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
  ring

/-- A terminal keeps all other face terms and its original grounding term. -/
def terminalRemainder (graph : Graph Cell) (u : Cell → ℝ) (p : Cell) (omitted : Face) : ℝ :=
  Face.sum (fun face => if face = omitted then 0 else graph.difference u p face) + graph.ground u p

private theorem row_eq_remainder (graph : Graph Cell) (u : Cell → ℝ) (p : Cell) (face : Face) :
    graph.row u p = terminalRemainder graph u p face + graph.difference u p face := by
  unfold Graph.row terminalRemainder
  rw [face_sum_remove (graph.difference u p) face]
  ring

/-- The reduced conductance contributes equal and opposite terms to the original terminal rows. -/
theorem terminal_rows (path : Corridor graph n) {u : Cell → ℝ} (rows : path.InteriorRows u) :
    graph.row u path.start = terminalRemainder graph u path.start (path.forward 0) + path.current u ∧
    graph.row u path.finish = terminalRemainder graph u path.finish (path.back (Fin.last n)) -
      path.current u := by
  have first := path.forwardShared 0
  have last := path.backShared (Fin.last n)
  have firstCurrent := path.edge_current_eq rows 0
  have lastCurrent := path.edge_current_eq rows (Fin.last n)
  constructor
  · rw [row_eq_remainder graph u path.start (path.forward 0)]
    change _ + graph.difference u (path.cell (0 : Fin (n + 1)).castSucc) (path.forward 0) = _
    rw [Graph.difference, first]
    exact congrArg (_ + ·) firstCurrent
  · rw [row_eq_remainder graph u path.finish (path.back (Fin.last n))]
    change _ + graph.difference u (path.cell (Fin.last n).succ) (path.back (Fin.last n)) = _
    rw [Graph.difference, last]
    unfold edgeCurrent at lastCurrent
    linarith

end Corridor
end Navier.TwoScaleCrossings
