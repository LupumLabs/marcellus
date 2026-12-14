import Navier.TwoScaleCrossings.CorridorLift
import Navier.GroundedPotential.Voxel

/-! A shared voxel pair has reciprocal adjacency and at most one face in each direction. -/

namespace Navier.TwoScaleCrossings.Corridor

open GroundedPotential

variable {Cell : Type*} {graph : Graph Cell} {n : ℕ}

/-- The graph interface for ordinary axis-adjacent voxel faces. -/
structure ReciprocalFaces (graph : Graph Cell) : Prop where
  reciprocal : ∀ {p q}, graph.Edge p q → graph.Edge q p
  uniqueFace : ∀ {p q f g}, graph.neighbor p f = some q →
    graph.neighbor p g = some q → f = g

private theorem interior_target (path : Corridor graph n) (i : Fin n) {p : Cell}
    (edge : graph.Edge (path.cell i.castSucc.succ) p) :
    p = path.cell i.castSucc.castSucc ∨ p = path.cell i.succ.succ := by
  let middle := path.interior i
  obtain ⟨face, contact⟩ := edge
  by_cases back : face = middle.back
  · rw [back, middle.backShared] at contact
    exact Or.inl (Option.some.inj contact).symm
  by_cases forward : face = middle.forward
  · rw [forward, middle.forwardShared] at contact
    exact Or.inr (Option.some.inj contact).symm
  rw [middle.noOther face back forward] at contact
  cases contact

theorem start_untouched (path : Corridor graph n) (topology : ReciprocalFaces graph)
    {face : Face} {q : Cell} (other : face ≠ path.forward 0)
    (contact : graph.neighbor path.start face = some q) : ¬ path.IsInterior q := by
  rintro ⟨i, rfl⟩
  have reverse : graph.Edge (path.cell i.castSucc.succ) path.start :=
    topology.reciprocal ⟨face, contact⟩
  rcases path.interior_target i reverse with previous | next
  · have firstEdge : i.castSucc = 0 := Fin.ext (congrArg Fin.val (path.simple previous)).symm
    have selected : graph.neighbor path.start (path.forward 0) = some (path.cell i.castSucc.succ) := by
      have zeroIndex : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
      simpa only [firstEdge, start, zeroIndex] using path.forwardShared (0 : Fin (n + 1))
    exact other (topology.uniqueFace contact selected)
  · have impossible := congrArg Fin.val (path.simple next)
    change 0 = i.val + 1 + 1 at impossible
    omega

theorem finish_untouched (path : Corridor graph n) (topology : ReciprocalFaces graph)
    {face : Face} {q : Cell} (other : face ≠ path.back (Fin.last n))
    (contact : graph.neighbor path.finish face = some q) : ¬ path.IsInterior q := by
  rintro ⟨i, rfl⟩
  have reverse : graph.Edge (path.cell i.castSucc.succ) path.finish :=
    topology.reciprocal ⟨face, contact⟩
  rcases path.interior_target i reverse with previous | next
  · have impossible := congrArg Fin.val (path.simple previous)
    change n + 1 = i.val at impossible
    omega
  · have toInterior : (Fin.last n).castSucc = i.castSucc.succ := by
      apply Fin.ext
      have indices := congrArg Fin.val (path.simple next)
      change n + 1 = i.val + 1 + 1 at indices
      change n = i.val + 1
      omega
    have selected : graph.neighbor path.finish (path.back (Fin.last n)) =
        some (path.cell i.castSucc.succ) := by
      simpa only [finish, Fin.succ_last, toInterior] using path.backShared (Fin.last n)
    exact other (topology.uniqueFace contact selected)

theorem terminal_rows_after_lift (path : Corridor graph n) (topology : ReciprocalFaces graph)
    (u : Cell → ℝ) :
    graph.row (path.liftInterior u) path.start =
      terminalRemainder graph u path.start (path.forward 0) + path.current u ∧
    graph.row (path.liftInterior u) path.finish =
      terminalRemainder graph u path.finish (path.back (Fin.last n)) - path.current u :=
  path.lifted_terminal_rows u (fun _ _ => path.start_untouched topology)
    (fun _ _ => path.finish_untouched topology)

private theorem path_cell_partition (path : Corridor graph n) (j : Fin (n + 2)) :
    path.cell j = path.start ∨ path.cell j = path.finish ∨ path.IsInterior (path.cell j) := by
  refine Fin.cases (Or.inl rfl) (fun k => Fin.lastCases ?_ (fun i => ?_) k) j
  · rw [Fin.succ_last]
    exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- An exterior row away from the terminals has no incident eliminated path edge. -/
theorem exterior_row_after_lift (path : Corridor graph n) (topology : ReciprocalFaces graph)
    (u : Cell → ℝ) {p : Cell} (kept : ¬ path.IsInterior p)
    (notStart : p ≠ path.start) (notFinish : p ≠ path.finish) :
    graph.row (path.liftInterior u) p = graph.row u p := by
  have noPathCell (j : Fin (n + 2)) : p ≠ path.cell j := by
    intro eq
    rcases path.path_cell_partition j with first | last | interior
    · exact notStart (eq.trans first)
    · exact notFinish (eq.trans last)
    · exact kept (eq ▸ interior)
  have keptNeighbor (f : Face) {q : Cell} (neighbor : graph.neighbor p f = some q) :
      ¬ path.IsInterior q := by
    rintro ⟨i, rfl⟩
    have reverse : graph.Edge (path.cell i.castSucc.succ) p :=
      topology.reciprocal ⟨f, neighbor⟩
    rcases path.interior_target i reverse with prev | next
    · exact noPathCell _ prev
    · exact noPathCell _ next
  have sameFace (face : Face) :
      graph.difference (path.liftInterior u) p face = graph.difference u p face := by
    unfold Graph.difference
    cases neighbor : graph.neighbor p face with
    | none => rfl
    | some q =>
      change path.liftInterior u p - path.liftInterior u q = u p - u q
      rw [path.lift_retained u kept, path.lift_retained u (keptNeighbor face neighbor)]
  simp [Graph.row, Face.sum, sameFace, Graph.ground, path.lift_retained u kept]

/-- The reduced terminal rows and untouched exterior rows are exactly the conditions
for the lifted field to solve the full original system. -/
theorem solution_lift_iff (path : Corridor graph n) (topology : ReciprocalFaces graph)
    (u : Cell → ℝ) :
    graph.Solution (path.liftInterior u) ↔
      terminalRemainder graph u path.start (path.forward 0) + path.current u =
        graph.source 1 path.start ∧
      terminalRemainder graph u path.finish (path.back (Fin.last n)) - path.current u =
        graph.source 1 path.finish ∧
      ∀ p, ¬ path.IsInterior p → p ≠ path.start → p ≠ path.finish →
        graph.row u p = graph.source 1 p := by
  have terminals := path.terminal_rows_after_lift topology u
  constructor
  · intro solved
    refine ⟨?_, ?_, fun p kept noStart noFinish => ?_⟩
    · rw [← terminals.1]
      exact solved path.start
    · rw [← terminals.2]
      exact solved path.finish
    · rw [← path.exterior_row_after_lift topology u kept noStart noFinish]
      exact solved p
  · rintro ⟨startRow, finishRow, exteriorRows⟩ p
    by_cases inside : path.IsInterior p
    · obtain ⟨i, rfl⟩ := inside
      exact path.lift_balances_interior u i
    by_cases first : p = path.start
    · exact first ▸ terminals.1.trans startRow
    by_cases last : p = path.finish
    · exact last ▸ terminals.2.trans finishRow
    exact (path.exterior_row_after_lift topology u inside first last).trans
      (exteriorRows p inside first last)

private def opposite : Face → Face
  | .xMin => .xMax
  | .xMax => .xMin
  | .yMin => .yMax
  | .yMax => .yMin
  | .zMin => .zMax
  | .zMax => .zMin

private theorem opposite_step {p q : GroundedPotential.Cell} {face : Face} (edge : p.step face = some q) :
    q.step (opposite face) = some p := by
  cases p
  cases q
  cases face <;> simp only [Cell.step, opposite] at edge ⊢
  all_goals split_ifs at * <;>
    simp_all only [reduceCtorEq, Option.some.injEq, Cell.mk.injEq, and_true, true_and]
  all_goals omega

private theorem step_face_unique {p q : GroundedPotential.Cell} {f g : Face}
    (first : p.step f = some q) (second : p.step g = some q) : f = g := by
  cases p
  cases q
  cases f <;> cases g <;> first
  | rfl
  | simp only [Cell.step, Option.some.injEq, Cell.mk.injEq] at first second
    try split_ifs at first second
    all_goals (simp_all only [reduceCtorEq, Option.some.injEq, Cell.mk.injEq]; omega)

/-- Every original induced voxel graph has reciprocal one-face adjacency. -/
theorem voxel_faces (mask : Mask) : ReciprocalFaces mask.graph := by
  constructor
  · intro p q edge
    obtain ⟨face, neighbor⟩ := edge
    exact ⟨opposite face, (mask.neighbor_iff_step q p _).2
      (opposite_step ((mask.neighbor_iff_step p q face).1 neighbor))⟩
  · intro p q f g first second
    exact step_face_unique ((mask.neighbor_iff_step p q f).1 first)
      ((mask.neighbor_iff_step p q g).1 second)


end Navier.TwoScaleCrossings.Corridor
