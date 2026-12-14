import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Rat

/-! Greedy chronological anchors for a nonempty chain of charged trace edges. -/

namespace Navier.FrozenTraceReplay

/-- One assignment for a visited trace. Indices start at the initial trace. -/
structure AnchorAssignment (Charge Trace : Type*) where
  traceIndex : ℕ
  trace : Trace
  anchorIndex : ℕ
  anchor : Trace
  pathCharge : Charge

/-- A trace is selected exactly when it assigns itself. -/
def AnchorAssignment.selected {Charge Trace : Type*} (entry : AnchorAssignment Charge Trace) :
    Bool :=
  entry.anchorIndex == entry.traceIndex

variable {Charge Trace : Type*}

/-- Follow a list of charged successors from its initial trace. -/
def traceAfter (first : Trace) : List (Charge × Trace) → Trace
  | [] => first
  | edge :: rest => traceAfter edge.2 rest

@[simp]
theorem traceAfter_append (first : Trace) (left right : List (Charge × Trace)) :
    traceAfter first (left ++ right) = traceAfter (traceAfter first left) right := by
  induction left generalizing first with
  | nil => rfl
  | cons edge left ih => exact ih edge.2

variable [AddCommMonoid Charge]

/-- The total budget of a list of charged successors. -/
def totalCharge (edges : List (Charge × Trace)) : Charge := (edges.map Prod.fst).sum

variable [LinearOrder Charge]

private def initialAssignment (first : Trace) : AnchorAssignment Charge Trace :=
  ⟨0, first, 0, first, 0⟩

private def advanceAnchor (ε : Charge) (current : AnchorAssignment Charge Trace)
    (edge : Charge × Trace) : AnchorAssignment Charge Trace :=
  let next := current.traceIndex + 1
  let charge := current.pathCharge + edge.1
  if charge ≤ ε then
    ⟨next, edge.2, current.anchorIndex, current.anchor, charge⟩
  else
    ⟨next, edge.2, next, edge.2, 0⟩

private def scanAnchorTail (ε : Charge) (current : AnchorAssignment Charge Trace) :
    List (Charge × Trace) → List (AnchorAssignment Charge Trace)
  | [] => []
  | edge :: rest =>
    let next := advanceAnchor ε current edge
    next :: scanAnchorTail ε next rest

/-- Visit each successor once. A crossing edge starts a new anchor at its endpoint. -/
def chronologicalAnchors (ε : Charge) (first : Trace) (edges : List (Charge × Trace)) :
    List (AnchorAssignment Charge Trace) :=
  let firstEntry := initialAssignment first
  firstEntry :: scanAnchorTail ε firstEntry edges

/-- The selected anchor entries, in chronological order. -/
def selectedAnchors (ε : Charge) (first : Trace) (edges : List (Charge × Trace)) :
    List (AnchorAssignment Charge Trace) :=
  (chronologicalAnchors ε first edges).filter AnchorAssignment.selected

private theorem advanceAnchor_position (ε : Charge) (current : AnchorAssignment Charge Trace)
    (edge : Charge × Trace) :
    (advanceAnchor ε current edge).traceIndex = current.traceIndex + 1 ∧
    (advanceAnchor ε current edge).trace = edge.2 := by
  by_cases within : current.pathCharge + edge.1 ≤ ε <;>
    simp [advanceAnchor, within]

private theorem scanAnchorTail_traces (ε : Charge) (current : AnchorAssignment Charge Trace)
    (edges : List (Charge × Trace)) :
    (scanAnchorTail ε current edges).map AnchorAssignment.trace = edges.map Prod.snd := by
  induction edges generalizing current with
  | nil => rfl
  | cons edge rest ih =>
    simp only [scanAnchorTail, List.map_cons, (advanceAnchor_position ε current edge).2, ih]

/-- The allocation covers every trace once in the input order, including repeated values. -/
theorem chronologicalAnchors_traces (ε : Charge) (first : Trace)
    (edges : List (Charge × Trace)) :
    (chronologicalAnchors ε first edges).map AnchorAssignment.trace = first :: edges.map Prod.snd :=
  congrArg (first :: ·) (scanAnchorTail_traces ε (initialAssignment first) edges)

private theorem scanAnchorTail_indices (ε : Charge) (current : AnchorAssignment Charge Trace)
    (edges : List (Charge × Trace)) :
    (scanAnchorTail ε current edges).map AnchorAssignment.traceIndex =
      List.range' (current.traceIndex + 1) edges.length := by
  induction edges generalizing current with
  | nil => rfl
  | cons edge rest ih =>
    simp only [scanAnchorTail, List.map_cons, ih, List.length_cons, List.range'_succ,
      (advanceAnchor_position ε current edge).1]

theorem chronologicalAnchors_indices (ε : Charge) (first : Trace)
    (edges : List (Charge × Trace)) :
    (chronologicalAnchors ε first edges).map AnchorAssignment.traceIndex =
      List.range (edges.length + 1) := by
  rw [chronologicalAnchors, List.map_cons, scanAnchorTail_indices]
  simp only [initialAssignment, List.range_eq_range', List.range'_succ]

private def ValidAnchorPath (ε : Charge) (first : Trace) (visited : List (Charge × Trace))
    (entry : AnchorAssignment Charge Trace) : Prop :=
  entry.traceIndex = visited.length ∧
  entry.trace = traceAfter first visited ∧
  entry.pathCharge ≤ ε ∧
  ∃ before path, visited = before ++ path ∧ entry.anchorIndex = before.length ∧
    entry.anchor = traceAfter first before ∧ entry.pathCharge = totalCharge path

private theorem advanceAnchor_valid {ε : Charge} (cap : 0 ≤ ε)
    {first : Trace} {visited : List (Charge × Trace)} {current : AnchorAssignment Charge Trace}
    (valid : ValidAnchorPath ε first visited current) (edge : Charge × Trace) :
    ValidAnchorPath ε first (visited ++ [edge]) (advanceAnchor ε current edge) := by
  obtain ⟨index, _, _, before, path, splitVisited, anchorIndex, anchorTrace, charge⟩ := valid
  refine ⟨?_, ?_, ?_⟩
  · simp [(advanceAnchor_position ε current edge).1, index]
  · simp [(advanceAnchor_position ε current edge).2, traceAfter]
  by_cases within : current.pathCharge + edge.1 ≤ ε
  · refine ⟨by simp [advanceAnchor, within], before, path ++ [edge], ?_, ?_, ?_, ?_⟩
    · rw [splitVisited, List.append_assoc]
    · simpa [advanceAnchor, within] using anchorIndex
    · simpa [advanceAnchor, within] using anchorTrace
    · simp only [advanceAnchor, if_pos within]
      simp [charge, totalCharge, List.sum_append]
  · refine ⟨by simpa [advanceAnchor, within] using cap, visited ++ [edge], [],
      by simp, ?_, ?_, by simp [advanceAnchor, within, totalCharge]⟩
    · simp [advanceAnchor, within, index]
    · simp [advanceAnchor, within, traceAfter]

private theorem scanAnchorTail_visited {ε : Charge} (cap : 0 ≤ ε)
    {first : Trace} {visited edges : List (Charge × Trace)}
    {current entry : AnchorAssignment Charge Trace}
    (valid : ValidAnchorPath ε first visited current)
    (assigned : entry ∈ scanAnchorTail ε current edges) :
    ∃ visited' remaining, visited ++ edges = visited' ++ remaining ∧
      ValidAnchorPath ε first visited' entry := by
  induction edges generalizing visited current with
  | nil => simp [scanAnchorTail] at assigned
  | cons edge rest ih =>
    have nextValid := advanceAnchor_valid cap valid edge
    rcases List.mem_cons.mp assigned with same | later
    · subst entry
      exact ⟨visited ++ [edge], rest, by simp, nextValid⟩
    · obtain ⟨visited', remaining, splitEdges, valid'⟩ := ih nextValid later
      exact ⟨visited', remaining, by simpa using splitEdges, valid'⟩

/-- An entry's charge is exactly the sum of the edges strictly after its anchor and
through the assigned trace. Both positions refer to the input chain. -/
theorem chronologicalAnchors_path {ε : Charge} (cap : 0 ≤ ε)
    {first : Trace} {edges : List (Charge × Trace)} {entry : AnchorAssignment Charge Trace}
    (assigned : entry ∈ chronologicalAnchors ε first edges) :
    entry.pathCharge ≤ ε ∧ ∃ before path remaining : List (Charge × Trace),
      edges = (before ++ path) ++ remaining ∧
      entry.anchorIndex = before.length ∧ entry.traceIndex = (before ++ path).length ∧
      entry.anchor = traceAfter first before ∧ entry.trace = traceAfter entry.anchor path ∧
      entry.pathCharge = totalCharge path := by
  have initialValid : ValidAnchorPath ε first [] (initialAssignment first) :=
    ⟨rfl, rfl, cap, [], [], rfl, rfl, rfl, rfl⟩
  obtain ⟨visited, remaining, edgesEq, valid⟩ :
      ∃ visited remaining, edges = visited ++ remaining ∧ ValidAnchorPath ε first visited entry :=
    by
      rcases List.mem_cons.mp assigned with same | later
      · subst entry
        exact ⟨[], edges, rfl, initialValid⟩
      · simpa only [List.nil_append] using scanAnchorTail_visited cap initialValid later
  obtain ⟨traceIndex, trace, within, before, path, rfl, anchorIndex, anchor, charge⟩ := valid
  exact ⟨within, before, path, remaining, edgesEq, anchorIndex, traceIndex, anchor,
    by simpa only [traceAfter_append, ← anchor] using trace, charge⟩

/-- A selected trace is represented by itself with zero assigned charge. -/
theorem selectedAnchors_exact {ε : Charge} (cap : 0 ≤ ε)
    {first : Trace} {edges : List (Charge × Trace)} {entry : AnchorAssignment Charge Trace}
    (chosen : entry ∈ selectedAnchors ε first edges) :
    entry.anchor = entry.trace ∧ entry.pathCharge = 0 := by
  obtain ⟨assigned, picked⟩ := List.mem_filter.mp chosen
  obtain ⟨_, before, path, _, _, anchorIndex, traceIndex, _, trace, charge⟩ :=
    chronologicalAnchors_path cap assigned
  have sameIndex : entry.anchorIndex = entry.traceIndex := by
    simpa [AnchorAssignment.selected] using picked
  rw [anchorIndex, traceIndex, List.length_append] at sameIndex
  have empty : path = [] := List.length_eq_zero_iff.mp (by omega)
  subst path
  exact ⟨trace.symm, charge⟩

private theorem scanAnchorTail_origin (ε : Charge) (current : AnchorAssignment Charge Trace)
    (edges : List (Charge × Trace)) {entry : AnchorAssignment Charge Trace}
    (assigned : entry ∈ scanAnchorTail ε current edges) :
    (entry.anchorIndex = current.anchorIndex ∧ entry.anchor = current.anchor) ∨
      ∃ origin ∈ scanAnchorTail ε current edges, origin.selected = true ∧
        origin.traceIndex = entry.anchorIndex ∧ origin.trace = entry.anchor := by
  induction edges generalizing current with
  | nil => simp [scanAnchorTail] at assigned
  | cons edge rest ih =>
    let next := advanceAnchor ε current edge
    have fromNext (index : entry.anchorIndex = next.anchorIndex)
        (trace : entry.anchor = next.anchor) :
        (entry.anchorIndex = current.anchorIndex ∧ entry.anchor = current.anchor) ∨
          ∃ origin ∈ next :: scanAnchorTail ε next rest, origin.selected = true ∧
            origin.traceIndex = entry.anchorIndex ∧ origin.trace = entry.anchor := by
      by_cases within : current.pathCharge + edge.1 ≤ ε
      · exact Or.inl ⟨by simpa [next, advanceAnchor, within] using index,
          by simpa [next, advanceAnchor, within] using trace⟩
      · exact Or.inr ⟨next, List.mem_cons_self, by simp [next, advanceAnchor, within,
          AnchorAssignment.selected], by simpa [next, advanceAnchor, within] using index.symm,
          by simpa [next, advanceAnchor, within] using trace.symm⟩
    rcases List.mem_cons.mp assigned with same | later
    · exact fromNext (congrArg AnchorAssignment.anchorIndex same)
        (congrArg AnchorAssignment.anchor same)
    · rcases ih next later with ⟨index, trace⟩ | ⟨origin, found, picked, index, trace⟩
      · exact fromNext index trace
      · exact Or.inr ⟨origin, List.mem_cons_of_mem _ found, picked, index, trace⟩

/-- Each assigned anchor is an actual selected trace at or before the assigned trace. -/
theorem chronologicalAnchors_origin {ε : Charge} (cap : 0 ≤ ε)
    {first : Trace} {edges : List (Charge × Trace)} {entry : AnchorAssignment Charge Trace}
    (assigned : entry ∈ chronologicalAnchors ε first edges) :
    entry.anchorIndex ≤ entry.traceIndex ∧
      ∃ origin ∈ selectedAnchors ε first edges,
        origin.traceIndex = entry.anchorIndex ∧ origin.trace = entry.anchor := by
  obtain ⟨_, before, path, _, _, index, traceIndex, _, _, _⟩ :=
    chronologicalAnchors_path cap assigned
  refine ⟨by simp [index, traceIndex], ?_⟩
  have initialSelected : initialAssignment first ∈ selectedAnchors ε first edges := by
    simp [selectedAnchors, chronologicalAnchors, initialAssignment, AnchorAssignment.selected]
  rcases List.mem_cons.mp assigned with same | later
  · subst entry
    exact ⟨initialAssignment first, initialSelected, rfl, rfl⟩
  · rcases scanAnchorTail_origin ε (initialAssignment first) edges later with
      ⟨index, trace⟩ | ⟨origin, found, picked, index, trace⟩
    · exact ⟨initialAssignment first, initialSelected, index.symm, trace.symm⟩
    · exact ⟨origin, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ found, picked⟩, index, trace⟩

section OrderedCharges

variable [IsOrderedCancelAddMonoid Charge]

private theorem scanAnchorTail_spend (ε : Charge) (edges : List (Charge × Trace))
    (nonneg : ∀ edge ∈ edges, 0 ≤ edge.1) (current : AnchorAssignment Charge Trace)
    (ordered : current.anchorIndex ≤ current.traceIndex) (accNonneg : 0 ≤ current.pathCharge) :
    let count := (scanAnchorTail ε current edges).countP AnchorAssignment.selected
    count • ε ≤ current.pathCharge + totalCharge edges ∧
      (0 < count → count • ε < current.pathCharge + totalCharge edges) := by
  induction edges generalizing current with
  | nil => simpa [scanAnchorTail, totalCharge]
  | cons edge rest ih =>
    have edgeNonneg := nonneg edge List.mem_cons_self
    have restNonneg : ∀ e ∈ rest, 0 ≤ e.1 := fun e mem => nonneg e (List.mem_cons_of_mem _ mem)
    let next := advanceAnchor ε current edge
    change let count := (next :: scanAnchorTail ε next rest).countP AnchorAssignment.selected
      count • ε ≤ current.pathCharge + totalCharge (edge :: rest) ∧
        (0 < count → count • ε < current.pathCharge + totalCharge (edge :: rest))
    by_cases within : current.pathCharge + edge.1 ≤ ε
    · have nextOrdered : next.anchorIndex ≤ next.traceIndex := by
        simpa [next, advanceAnchor, within] using ordered.trans (Nat.le_succ _)
      have nextNonneg : 0 ≤ next.pathCharge := by
        simpa [next, advanceAnchor, within] using add_nonneg accNonneg edgeNonneg
      have keep : ¬ next.selected := by
        simpa [next, advanceAnchor, within, AnchorAssignment.selected] using
          (Nat.lt_succ_of_le ordered).ne
      dsimp only
      rw [List.countP_cons_of_neg keep]
      simpa [next, advanceAnchor, within, totalCharge, add_assoc] using
        ih restNonneg next nextOrdered nextNonneg
    · have nextOrdered : next.anchorIndex ≤ next.traceIndex := by simp [next, advanceAnchor, within]
      have nextNonneg : 0 ≤ next.pathCharge := by simp [next, advanceAnchor, within]
      have pick : next.selected := by simp [next, advanceAnchor, within, AnchorAssignment.selected]
      have restSpend : (scanAnchorTail ε next rest).countP AnchorAssignment.selected • ε ≤
          totalCharge rest := by
        simpa [next, advanceAnchor, within] using (ih restNonneg next nextOrdered nextNonneg).1
      dsimp only
      rw [List.countP_cons_of_pos pick]
      have spent : ((scanAnchorTail ε next rest).countP AnchorAssignment.selected + 1) • ε <
          current.pathCharge + totalCharge (edge :: rest) := by
        rw [succ_nsmul]
        simpa [totalCharge, add_comm, add_left_comm, add_assoc] using
          add_lt_add_of_lt_of_le (lt_of_not_ge within) restSpend
      exact ⟨spent.le, fun _ => spent⟩

/-- Each reset spends a disjoint segment of charge strictly exceeding the cap. The first
anchor is free. This inequality bounds the count without rounding the input charges. -/
theorem selectedAnchors_spend (ε : Charge) (first : Trace) (edges : List (Charge × Trace))
    (nonneg : ∀ edge ∈ edges, 0 ≤ edge.1) :
    let count := (selectedAnchors ε first edges).length - 1
    count • ε ≤ totalCharge edges ∧ (0 < count → count • ε < totalCharge edges) := by
  simpa [selectedAnchors, chronologicalAnchors, initialAssignment, AnchorAssignment.selected,
    List.countP_eq_length_filter] using
    scanAnchorTail_spend ε edges nonneg (initialAssignment first) (by simp [initialAssignment])
      (by simp [initialAssignment])

/-- Each local charge bounds the distance from its predecessor trace. -/
def EdgeChargesBound (distance : Trace → Trace → Charge) (first : Trace) :
    List (Charge × Trace) → Prop
  | [] => True
  | edge :: rest => distance first edge.2 ≤ edge.1 ∧ EdgeChargesBound distance edge.2 rest

omit [AddCommMonoid Charge] [IsOrderedCancelAddMonoid Charge] in
private theorem edgeChargesBound_append (distance : Trace → Trace → Charge) (first : Trace)
    (left right : List (Charge × Trace)) :
    EdgeChargesBound distance first (left ++ right) ↔
      EdgeChargesBound distance first left ∧ EdgeChargesBound distance (traceAfter first left) right := by
  induction left generalizing first with
  | nil => simp [EdgeChargesBound, traceAfter]
  | cons edge rest ih => simp [EdgeChargesBound, traceAfter, ih, and_assoc]

private theorem distance_le_totalCharge (distance : Trace → Trace → Charge)
    (self : ∀ a, distance a a = 0) (triangle : ∀ a b c, distance a c ≤ distance a b + distance b c)
    {first : Trace} {edges : List (Charge × Trace)}
    (bounded : EdgeChargesBound distance first edges) :
    distance first (traceAfter first edges) ≤ totalCharge edges := by
  induction edges generalizing first with
  | nil => simp [totalCharge, traceAfter, self]
  | cons edge rest ih =>
    exact (triangle first edge.2 (traceAfter edge.2 rest)).trans
      (add_le_add bounded.1 (ih bounded.2))

/-- The residual bound applies to any distance with the triangle inequality, including
row one-norm and the sum of row one-norm and absolute offset difference. -/
theorem chronologicalAnchors_distance_le {ε : Charge} (cap : 0 ≤ ε)
    (distance : Trace → Trace → Charge) (self : ∀ a, distance a a = 0)
    (triangle : ∀ a b c, distance a c ≤ distance a b + distance b c)
    {first : Trace} {edges : List (Charge × Trace)} {entry : AnchorAssignment Charge Trace}
    (bounded : EdgeChargesBound distance first edges)
    (assigned : entry ∈ chronologicalAnchors ε first edges) :
    distance entry.anchor entry.trace ≤ ε := by
  obtain ⟨within, before, path, remaining, rfl, _, _, anchor, trace, charge⟩ :=
    chronologicalAnchors_path cap assigned
  have visitedBound :=
    ((edgeChargesBound_append distance first (before ++ path) remaining).mp bounded).1
  have pathBound := ((edgeChargesBound_append distance first before path).mp visitedBound).2
  rw [trace, anchor]
  exact (distance_le_totalCharge distance self triangle pathBound).trans
    (by simpa only [charge] using within)

end OrderedCharges

section Ceiling

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- The selected anchor count is at most one plus the ceiling of length over tolerance. -/
theorem selectedAnchors_count_le {ε : K} (cap : 0 < ε) (first : Trace)
    (edges : List (K × Trace)) (nonneg : ∀ edge ∈ edges, 0 ≤ edge.1) :
    (selectedAnchors ε first edges).length ≤ 1 + ⌈totalCharge edges / ε⌉₊ := by
  let count := (selectedAnchors ε first edges).length - 1
  have spent : (count : K) * ε ≤ totalCharge edges := by
    simpa only [nsmul_eq_mul] using (selectedAnchors_spend ε first edges nonneg).1
  have countLe : count ≤ ⌈totalCharge edges / ε⌉₊ :=
    Nat.cast_le.mp (((le_div_iff₀ cap).2 spent).trans (Nat.le_ceil _))
  dsimp only [count] at countLe
  omega

end Ceiling

example : (selectedAnchors (0 : ℚ) (4 : ℕ) []).map AnchorAssignment.trace = [4] := by
  decide +kernel

-- Equality keeps the current anchor, and an oversized charge resets at the next trace.
example :
    (chronologicalAnchors (1 : ℚ) (0 : ℕ)
      [(1 / 2, 1), (1 / 2, 2), (2, 3), (0, 3), (1, 4), (1 / 2, 5)]).map
      (fun entry => (entry.anchorIndex, entry.pathCharge)) =
        [(0, 0), (0, 1 / 2), (0, 1), (3, 0), (3, 0), (3, 1), (6, 0)] := by
  decide +kernel

example :
    (selectedAnchors (0 : ℚ) (0 : ℕ) [(0, 1), (1, 2), (0, 3)]).map
      AnchorAssignment.traceIndex = [0, 2] := by decide +kernel

end Navier.FrozenTraceReplay
