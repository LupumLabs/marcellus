import Max.Remeshing.RemeshingWhitneyWriteHaloStripGraph

/-! The strip edge labels determine segment endpoints, independently of orientation. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

set_option autoImplicit false

variable {n : ℕ}

/-- The strip's vertex labels have distinct physical coordinates. -/
theorem point_injective (n : ℕ) : Function.Injective (@point n) := by
  have line_ne_left (i : Fin (n + 1)) : (i.val : ℚ) ≠ -1 := by
    have nonnegative : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
    linarith
  have line_ne_right (i : Fin (n + 1)) : (i.val : ℚ) ≠ (n : ℚ) + 1 := by
    exact ne_of_lt (by exact_mod_cast i.isLt)
  have caps_ne : (-1 : ℚ) ≠ (n : ℚ) + 1 := by
    have nonnegative : 0 ≤ (n : ℚ) := Nat.cast_nonneg _
    linarith
  intro a b equal
  cases a <;> cases b <;> simp only [point, Prod.mk.injEq] at equal
  all_goals try first
    | exact (line_ne_left _ equal.1).elim
    | exact (line_ne_left _ equal.1.symm).elim
    | exact (line_ne_right _ equal.1).elim
    | exact (line_ne_right _ equal.1.symm).elim
    | exact (caps_ne equal.1).elim
    | exact (caps_ne equal.1.symm).elim
  case line.line i h j k =>
    have column : i = j := Fin.ext (by exact_mod_cast equal.1)
    have heightQ : (h.val : ℚ) = (k.val : ℚ) := by linarith only [equal.2]
    have height : h = k := Fin.ext (by exact_mod_cast heightQ)
    rw [column, height]
  case left.left a b => cases a <;> cases b <;> norm_num at equal <;> rfl
  case right.right a b => cases a <;> cases b <;> norm_num at equal <;> rfl
  case left.midpoint a => cases a <;> norm_num at equal
  case midpoint.left b => cases b <;> norm_num at equal
  case midpoint.midpoint => rfl

/-- Recover the common edge from its ordered vertex pair. The column and height tests
distinguish vertical, horizontal and diagonal lattice edges. -/
private def commonOfEnds : Vertex n × Vertex n → Option (Common n)
  | (.line i h, .line j k) =>
    if i = j then some (.vertical i (h != 0))
    else if hi : i.val < n then
      if h = k then some (.horizontal ⟨i.val, hi⟩ h) else some (.diagonal ⟨i.val, hi⟩ (h != 0))
    else none
  | (.line _ h, .left t) => some (if h = 1 then .leftSpoke t else .leftSide t)
  | (.line _ h, .right t) => some (if h = 1 then .rightSpoke t else .rightSide t)
  | (.right _, .right _) => some .rightBase
  | _ => none

private theorem successive_columns (i : Fin n) : i.castSucc ≠ i.succ := by
  intro equal
  have impossible := congrArg Fin.val equal
  simp at impossible

private theorem commonOfEnds_correct (e : Common n) : commonOfEnds (commonEnds e) = some e := by
  cases e with
  | vertical i t => cases t <;> simp [commonEnds, commonOfEnds]
  | horizontal i h => simp [commonEnds, commonOfEnds, successive_columns, i.isLt]
  | diagonal i t => cases t <;> simp [commonEnds, commonOfEnds, successive_columns, i.isLt]
  | leftSpoke t | leftSide t | rightSpoke t | rightSide t =>
    cases t <;> simp [commonEnds, commonOfEnds]
  | rightBase => rfl

private theorem commonEnds_injective : Function.Injective (@commonEnds n) := by
  intro a b equal
  exact Option.some.inj ((commonOfEnds_correct a).symm.trans
    ((congrArg commonOfEnds equal).trans (commonOfEnds_correct b)))

private theorem coarseEnds_injective : Function.Injective (@coarseEnds n) := by
  intro a b equal
  rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
  · exact congrArg Sum.inl (commonEnds_injective equal)
  · have impossible := (commonOfEnds_correct a).symm.trans (congrArg commonOfEnds equal)
    cases impossible
  · have impossible := (commonOfEnds_correct b).symm.trans (congrArg commonOfEnds equal.symm)
    cases impossible
  · rfl

private theorem fineEnds_injective : Function.Injective (@fineEnds n) := by
  intro a b equal
  rcases a with a | i <;> rcases b with b | j
  · exact congrArg Sum.inl (commonEnds_injective equal)
  · have impossible := (commonOfEnds_correct a).symm.trans (congrArg commonOfEnds equal)
    fin_cases j <;> cases impossible
  · have impossible := (commonOfEnds_correct b).symm.trans (congrArg commonOfEnds equal.symm)
    fin_cases i <;> cases impossible
  · fin_cases i <;> fin_cases j <;> simp_all [fineEnds, Matrix.cons_val_two]

private def vertexRank : Vertex n → ℕ
  | .line i h => 3 * i.val + h.val
  | .left false => 3 * (n + 1)
  | .left true => 3 * (n + 1) + 1
  | .right false => 3 * (n + 1) + 2
  | .right true => 3 * (n + 1) + 3
  | .midpoint => 3 * (n + 1) + 4

private theorem commonEnds_increasing (e : Common n) :
    vertexRank (commonEnds e).1 < vertexRank (commonEnds e).2 := by
  cases e with
  | horizontal i h => simp [commonEnds, vertexRank, Fin.val_succ]
  | diagonal i t | vertical i t => cases t <;> simp [commonEnds, vertexRank, Fin.val_succ]
  | leftSpoke t | leftSide t | rightSpoke t | rightSide t =>
    cases t <;> simp [commonEnds, vertexRank]
    all_goals omega
  | rightBase => simp [commonEnds, vertexRank]

private theorem coarseEnds_increasing (e : CoarseEdge n) :
    vertexRank (coarseEnds e).1 < vertexRank (coarseEnds e).2 := by
  rcases e with e | ⟨⟩
  · exact commonEnds_increasing e
  · simp [coarseEnds, vertexRank]

private theorem fineEnds_increasing (e : FineEdge n) :
    vertexRank (fineEnds e).1 < vertexRank (fineEnds e).2 := by
  rcases e with e | k
  · exact commonEnds_increasing e
  · fin_cases k <;> simp [fineEnds, vertexRank, Matrix.cons_val_two]

private theorem pointPair_injective : Function.Injective (Prod.map (@point n) (@point n)) := by
  intro a b equal
  exact Prod.ext (point_injective n (congrArg Prod.fst equal)) (point_injective n (congrArg Prod.snd equal))

private theorem edge_key_injective {ι : Type*} {ends : ι → Vertex n × Vertex n}
    (injective : Function.Injective ends)
    (increasing : ∀ e, vertexRank (ends e).1 < vertexRank (ends e).2) {a b : ι}
    (equal : Prod.map point point (ends a) = Prod.map point point (ends b) ∨
      Prod.map point point (ends a) = (Prod.map point point (ends b)).swap) : a = b := by
  rcases equal with equal | reversed
  · exact injective (pointPair_injective equal)
  · have reverse : ends a = (ends b).swap := pointPair_injective reversed
    have ordered := increasing a
    rw [reverse] at ordered
    exact (lt_asymm (increasing b) ordered).elim

/-- Physical endpoints in the stored coarse edge orientation. -/
def coarseEdgeKey (e : CoarseEdge n) : PointQ × PointQ := Prod.map point point (coarseEnds e)

/-- Physical endpoints in the stored fine edge orientation. -/
def fineEdgeKey (e : FineEdge n) : PointQ × PointQ := Prod.map point point (fineEnds e)

/-- A physical segment has a unique coarse edge label, including at the boundary. -/
theorem coarse_edge_key_injective {a b : CoarseEdge n}
    (equal : coarseEdgeKey a = coarseEdgeKey b ∨ coarseEdgeKey a = (coarseEdgeKey b).swap) : a = b :=
  edge_key_injective coarseEnds_injective coarseEnds_increasing equal

/-- A physical segment has a unique fine edge label, including along the split base. -/
theorem fine_edge_key_injective {a b : FineEdge n}
    (equal : fineEdgeKey a = fineEdgeKey b ∨ fineEdgeKey a = (fineEdgeKey b).swap) : a = b :=
  edge_key_injective fineEnds_injective fineEnds_increasing equal

/-- Actual corner coordinates in a coarse triangle's cyclic order. -/
def coarseCornerPair (c : Cell n) (k : Fin 3) : PointQ × PointQ :=
  (point (coarseVertices c k), point (coarseVertices c (next k)))

private theorem coarseCornerPair_eq_orient (c : Cell n) (k : Fin 3) :
    coarseCornerPair c k = orient (coarseEdgeKey (coarseIncidence c k).1) (coarseIncidence c k).2 := by
  have endpoints := congrArg (Prod.map point point) (coarse_endpoints c k)
  change Prod.map point point (coarseVertices c k, coarseVertices c (next k)) = _
  rw [← endpoints]
  cases (coarseIncidence c k).2 <;> rfl

private theorem orient_eq_or_swap_iff {V : Type*} (p q : V × V) (a b : Bool) :
    (orient p a = orient q b ∨ orient p a = (orient q b).swap) ↔ p = q ∨ p = q.swap := by
  cases a <;> cases b <;> simp [orient, Prod.swap_eq_iff_eq_swap, or_comm]

/-- The catalogue face-dual graph is precisely the graph of full shared corner pairs. -/
theorem adjacent_iff_corner_pairs (c d : Cell n) :
    Adjacent c d ↔ c ≠ d ∧ ∃ k l,
      coarseCornerPair c k = coarseCornerPair d l ∨ coarseCornerPair c k = (coarseCornerPair d l).swap := by
  constructor
  · rintro ⟨distinct, k, l, equal⟩
    refine ⟨distinct, k, l, ?_⟩
    rw [coarseCornerPair_eq_orient, coarseCornerPair_eq_orient, orient_eq_or_swap_iff, equal]
    exact Or.inl rfl
  · rintro ⟨distinct, k, l, equal⟩
    refine ⟨distinct, k, l, coarse_edge_key_injective ?_⟩
    rwa [coarseCornerPair_eq_orient, coarseCornerPair_eq_orient, orient_eq_or_swap_iff] at equal

end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.point_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.point_injective

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.coarse_edge_key_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.coarse_edge_key_injective

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.fine_edge_key_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.fine_edge_key_injective

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.adjacent_iff_corner_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.adjacent_iff_corner_pairs
