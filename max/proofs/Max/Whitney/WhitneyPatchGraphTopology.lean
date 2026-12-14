import Max.Whitney.WhitneyPatchTreeTopology
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Patch graphs with an arbitrary declared seam list. Seam `s` joins `left s` to `right s`, and
the checker admits a declaration when `left s < right s`. The occurrence graph of an edge keeps
the patches containing it and the declared seams between them. `EarlierNeighbors` is the
stateless scan: every occurrence above the least needs a declared seam from a lower occurrence.
It implies a connected occurrence graph without a graph search, but connectivity does not imply
it. On a rooted parent array with seams `(parent j, j.succ)` it is exactly the tree checker's
top count. -/

namespace Max.WhitneyPatchGraphTopology

open WhitneyPatchTreeTopology (tree tree_adj Subtree RunningIntersection Rooted Admitted IsTop top
  subtree_iff_unique_top subtree_iff_tops)

set_option autoImplicit false

section General

variable {n : ℕ} {σ : Type*} (left right : σ → Fin (n + 1))

/-- The undirected patch graph with one arc per declared seam. Repeated pairs add nothing. -/
def graph : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b => ∃ s, left s = a ∧ right s = b

theorem graph_adj {a b : Fin (n + 1)} : (graph left right).Adj a b ↔
    a ≠ b ∧ ((∃ s, left s = a ∧ right s = b) ∨ ∃ s, left s = b ∧ right s = a) :=
  SimpleGraph.fromRel_adj _ a b

/-- The checker's declaration test: each seam runs from a lower to a higher patch. -/
def Ordered : Prop := ∀ s, left s < right s

/-- The occurrence graph of `e`: its patches and the declared seams between two of them. -/
def occurrenceGraph {E : Type*} (active : Fin (n + 1) → Set E) (e : E) :
    SimpleGraph {i | e ∈ active i} :=
  (graph left right).induce {i | e ∈ active i}

theorem occurrenceGraph_adj {E : Type*} (active : Fin (n + 1) → Set E) (e : E)
    {u v : {i | e ∈ active i}} : (occurrenceGraph left right active e).Adj u v ↔
      u ≠ v ∧ ∃ s, (left s = u.1 ∧ right s = v.1) ∨ (left s = v.1 ∧ right s = u.1) := by
  change (graph left right).Adj u.1 v.1 ↔ _
  rw [graph_adj, Subtype.coe_ne_coe, exists_or]

/-- Any two members of `s` are joined by declared seams inside `s`. The empty set qualifies. -/
def Linked (s : Set (Fin (n + 1))) : Prop := ((graph left right).induce s).Preconnected

/-- Every edge has a preconnected occurrence graph. -/
def Glued {E : Type*} (active : Fin (n + 1) → Set E) : Prop :=
  ∀ e, (occurrenceGraph left right active e).Preconnected

theorem glued_iff {E : Type*} (active : Fin (n + 1) → Set E) :
    Glued left right active ↔ ∀ e, Linked left right {i | e ∈ active i} := Iff.rfl

/-- Every member of `s` above its least member has a declared seam from a lower member. -/
def EarlierNeighbors (s : Set (Fin (n + 1))) : Prop :=
  ∀ i ∈ s, (∃ k ∈ s, k < i) → ∃ t, right t = i ∧ left t ∈ s ∧ left t < i

private theorem exists_least {s : Set (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ s) :
    ∃ m ∈ s, ∀ k ∈ s, m ≤ k := by
  obtain ⟨m, hm, low⟩ := wellFounded_lt.has_min s ⟨i, hi⟩
  exact ⟨m, hm, fun k hk => not_lt.mp (low k hk)⟩

/-- A successful scan proves connectivity: lower neighbors descend to the least member. -/
theorem EarlierNeighbors.linked {s : Set (Fin (n + 1))} (scan : EarlierNeighbors left right s) :
    Linked left right s := by
  intro u v
  obtain ⟨m, hm, low⟩ := exists_least u.2
  have down (i : Fin (n + 1)) (hi : i ∈ s) :
      ((graph left right).induce s).Reachable ⟨i, hi⟩ ⟨m, hm⟩ := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      rcases eq_or_lt_of_le (low i hi) with same | lt
      · subst same
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨t, ht, hl, hlt⟩ := scan i hi ⟨m, hm, lt⟩
        have adj : ((graph left right).induce s).Adj ⟨i, hi⟩ ⟨left t, hl⟩ :=
          (graph_adj left right).mpr ⟨hlt.ne', Or.inr ⟨t, rfl, ht⟩⟩
        exact adj.reachable.trans (ih (left t) hlt hl)
  exact (down u.1 u.2).trans (down v.1 v.2).symm

theorem glued_of_earlierNeighbors {E : Type*} {active : Fin (n + 1) → Set E}
    (scan : ∀ e, EarlierNeighbors left right {i | e ∈ active i}) : Glued left right active :=
  fun e => (scan e).linked left right

section Scan

variable [Fintype σ]

instance : Decidable (Ordered left right) := inferInstanceAs (Decidable (∀ s, left s < right s))

/-- Whether an occurrence precedes index `i`. A single pass keeps this as one flag. -/
def seen (occurs : Fin (n + 1) → Bool) (i : Fin (n + 1)) : Bool :=
  decide (∃ k, k < i ∧ occurs k = true)

/-- Whether a declared seam reaches index `i` from an earlier occurrence. -/
def fed (occurs : Fin (n + 1) → Bool) (i : Fin (n + 1)) : Bool :=
  decide (∃ t, right t = i ∧ left t < i ∧ occurs (left t) = true)

/-- The test at one index: absent, the first occurrence, or fed by an earlier one. -/
def earlierAt (occurs : Fin (n + 1) → Bool) (i : Fin (n + 1)) : Bool :=
  !occurs i || !seen occurs i || fed left right occurs i

/-- The whole word passes every index test. -/
def scan (occurs : Fin (n + 1) → Bool) : Bool := decide (∀ i, earlierAt left right occurs i = true)

theorem seen_zero (occurs : Fin (n + 1) → Bool) : seen occurs 0 = false := by
  simp [seen]

/-- The flag after index `i` is the flag before it or the occurrence at it. -/
theorem seen_succ (occurs : Fin (n + 1) → Bool) (i : Fin n) :
    seen occurs i.succ = (seen occurs i.castSucc || occurs i.castSucc) := by
  rw [Bool.eq_iff_iff]
  simp only [seen, decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨k, lt, hk⟩
    rcases (Fin.le_castSucc_iff.mpr lt).lt_or_eq with lt | rfl
    · exact Or.inl ⟨k, lt, hk⟩
    · exact Or.inr hk
  · rintro (⟨k, lt, hk⟩ | hk)
    · exact ⟨k, lt.trans Fin.castSucc_lt_succ, hk⟩
    · exact ⟨i.castSucc, Fin.castSucc_lt_succ, hk⟩

theorem earlierAt_iff (occurs : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    earlierAt left right occurs i = true ↔ occurs i = true → (∃ k, k < i ∧ occurs k = true) →
      ∃ t, right t = i ∧ left t < i ∧ occurs (left t) = true := by
  simp only [earlierAt, seen, fed, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ((absent | first) | hfed) present earlier
    · exact absurd present (by simp [absent])
    · exact (first earlier).elim
    · exact hfed
  · intro h
    by_cases present : occurs i = true
    · by_cases earlier : ∃ k, k < i ∧ occurs k = true
      · exact Or.inr (h present earlier)
      · exact Or.inl (Or.inr earlier)
    · exact Or.inl (Or.inl (by simpa using present))

/-- The index tests on an occurrence word are the scan on its occurrence set. -/
theorem earlierNeighbors_iff (occurs : Fin (n + 1) → Bool) :
    EarlierNeighbors left right {i | occurs i = true} ↔
      ∀ i, earlierAt left right occurs i = true := by
  refine forall_congr' fun i => ?_
  rw [earlierAt_iff]
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h present ⟨k, lt, hk⟩
    obtain ⟨t, ht, hl, hlt⟩ := h present ⟨k, hk, lt⟩
    exact ⟨t, ht, hlt, hl⟩
  · intro h present ⟨k, hk, lt⟩
    obtain ⟨t, ht, hlt, hl⟩ := h present ⟨k, lt, hk⟩
    exact ⟨t, ht, hl, hlt⟩

/-- The scan as one outer pass over the patch indices. In this Lean model each step re-enumerates
the earlier patches for `seen` and the seams for `fed`, so the cost is quadratic per edge word;
the Rust kernel's cost is a separate matter. -/
theorem scan_eq_all (occurs : Fin (n + 1) → Bool) :
    scan left right occurs = (List.finRange (n + 1)).all (earlierAt left right occurs) := by
  rw [Bool.eq_iff_iff, scan, decide_eq_true_eq, List.all_eq_true]
  simp only [List.mem_finRange, true_implies]

theorem scan_iff (occurs : Fin (n + 1) → Bool) :
    scan left right occurs = true ↔ EarlierNeighbors left right {i | occurs i = true} := by
  rw [scan, decide_eq_true_eq, earlierNeighbors_iff]

/-- Accepted words that record actual membership glue every edge. -/
theorem glued_of_scan {E : Type*} (active : Fin (n + 1) → Set E) (words : E → Fin (n + 1) → Bool)
    (membership : ∀ e i, words e i = true ↔ e ∈ active i)
    (accepted : ∀ e, scan left right (words e) = true) : Glued left right active := by
  refine glued_of_earlierNeighbors left right fun e => ?_
  rw [show {i | e ∈ active i} = {i | words e i = true} from
    Set.ext fun i => (membership e i).symm, ← scan_iff]
  exact accepted e

end Scan
end General

namespace Path021

/-- Seams `{0, 2}` and `{1, 2}`: the path `0 - 2 - 1`. -/
def left : Fin 2 → Fin 3 := ![0, 1]
def right : Fin 2 → Fin 3 := ![2, 2]

/-- The same seams and the pair `{0, 1}`. -/
def left' : Fin 3 → Fin 3 := ![0, 1, 0]
def right' : Fin 3 → Fin 3 := ![2, 2, 1]

/-- An edge on all three patches. -/
def everywhere : Fin 3 → Bool := fun _ => true

theorem ordered : Ordered left right ∧ Ordered left' right' := by decide

/-- The occurrence set is connected through patch `2`. -/
theorem linked : Linked left right {i | everywhere i = true} := by
  let G := (graph left right).induce {i | everywhere i = true}
  have h0 : G.Adj ⟨0, rfl⟩ ⟨2, rfl⟩ := (graph_adj left right).mpr ⟨by decide, Or.inl ⟨0, rfl, rfl⟩⟩
  have h1 : G.Adj ⟨1, rfl⟩ ⟨2, rfl⟩ := (graph_adj left right).mpr ⟨by decide, Or.inl ⟨1, rfl, rfl⟩⟩
  have hub (u : {i | everywhere i = true}) : G.Reachable u ⟨2, rfl⟩ := by
    obtain ⟨u, hu⟩ := u
    fin_cases u
    exacts [h0.reachable, h1.reachable, SimpleGraph.Reachable.refl _]
  exact fun u v => (hub u).trans (hub v).symm

/-- Patch `1` is above patch `0` but has no declared seam from below. -/
theorem rejected : ¬ EarlierNeighbors left right {i | everywhere i = true} := by
  rw [← scan_iff]
  decide

theorem repaired : EarlierNeighbors left' right' {i | everywhere i = true} := by
  rw [← scan_iff]
  decide

/-- The scan is sufficient for connectivity, not necessary. -/
theorem not_necessary : ∃ s : Set (Fin 3), Linked left right s ∧ ¬ EarlierNeighbors left right s :=
  ⟨_, linked, rejected⟩

end Path021

/-! Rooted trees are the seam lists `(parent j, j.succ)`. -/

namespace Tree

variable {n : ℕ} (parent : Fin n → Fin (n + 1))

theorem graph_eq : graph parent Fin.succ = tree parent := by
  ext a b
  rw [graph_adj, tree_adj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    exacts [Or.inr ⟨j, rfl, rfl⟩, Or.inl ⟨j, rfl, rfl⟩]
  · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
    exacts [Or.inr ⟨j, rfl, rfl⟩, Or.inl ⟨j, rfl, rfl⟩]

theorem ordered_iff : Ordered parent Fin.succ ↔ Rooted parent := Iff.rfl

theorem linked_iff (s : Set (Fin (n + 1))) : Linked parent Fin.succ s ↔ Subtree parent s := by
  rw [Linked, graph_eq]
  rfl

theorem glued_iff {E : Type*} (active : Fin (n + 1) → Set E) :
    Glued parent Fin.succ active ↔ RunningIntersection active parent :=
  forall_congr' fun e => linked_iff parent {i | e ∈ active i}

variable {parent}

/-- A top of a scanned set is its least member. -/
private theorem top_least {s : Set (Fin (n + 1))}
    (scan : EarlierNeighbors parent Fin.succ s) {t : Fin (n + 1)} (ht : IsTop parent s t) :
    ∀ k ∈ s, t ≤ k := by
  intro k hk
  by_contra lt
  obtain ⟨j, rfl, hp, -⟩ := scan t ht.1 ⟨k, hk, not_le.mp lt⟩
  exact ht.2 j rfl hp

/-- On rooted parents, the scan accepts exactly the sets with at most one top. -/
theorem earlierNeighbors_iff_unique_top (rooted : Rooted parent) (s : Set (Fin (n + 1))) :
    EarlierNeighbors parent Fin.succ s ↔ ∀ t t', IsTop parent s t → IsTop parent s t' → t = t' := by
  constructor
  · intro scan t t' ht ht'
    exact le_antisymm (top_least scan ht t' ht'.1) (top_least scan ht' t ht.1)
  · intro unique i hi ⟨k, hk, lt⟩
    obtain ⟨m, hm, low⟩ := exists_least hk
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (Fin.not_lt_zero k lt).elim
    refine ⟨j, rfl, ?_, rooted j⟩
    by_contra hp
    have top_i : IsTop parent s j.succ := ⟨hi, fun j' same hp' => hp (Fin.succ_inj.mp same ▸ hp')⟩
    have top_m : IsTop parent s m :=
      ⟨hm, fun j' same hp' => absurd (low _ hp') (not_le.mpr (same ▸ rooted j'))⟩
    exact absurd (low k hk) (not_le.mpr (unique _ _ top_i top_m ▸ lt))

theorem earlierNeighbors_iff_subtree (rooted : Rooted parent) (s : Set (Fin (n + 1))) :
    EarlierNeighbors parent Fin.succ s ↔ Subtree parent s :=
  (earlierNeighbors_iff_unique_top rooted s).trans (subtree_iff_unique_top rooted s).symm

/-- The graph scan of an occurrence word is the tree checker's top count. -/
theorem scan_iff_tops (rooted : Rooted parent) (occurs : Fin (n + 1) → Bool) :
    scan parent Fin.succ occurs = true ↔
      (Finset.univ.filter fun i => top parent occurs i = true).card ≤ 1 := by
  rw [scan_iff, earlierNeighbors_iff_subtree rooted, subtree_iff_tops rooted]

/-- An admitted rooted tree passes the scan on every edge and is glued. -/
theorem admitted_scan {E : Type*} {active : Fin (n + 1) → Set E} (admitted : Admitted active parent)
    (e : E) : EarlierNeighbors parent Fin.succ {i | e ∈ active i} :=
  (earlierNeighbors_iff_subtree admitted.rooted _).mpr (admitted.running e)

theorem admitted_glued {E : Type*} {active : Fin (n + 1) → Set E}
    (admitted : Admitted active parent) :
    Ordered parent Fin.succ ∧ Glued parent Fin.succ active :=
  ⟨admitted.rooted, (glued_iff parent active).mpr admitted.running⟩

end Tree
end Max.WhitneyPatchGraphTopology

/-- info: 'Max.WhitneyPatchGraphTopology.EarlierNeighbors.linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.EarlierNeighbors.linked

/-- info: 'Max.WhitneyPatchGraphTopology.earlierNeighbors_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.earlierNeighbors_iff

/-- info: 'Max.WhitneyPatchGraphTopology.seen_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.seen_succ

/-- info: 'Max.WhitneyPatchGraphTopology.glued_of_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.glued_of_scan

/-- info: 'Max.WhitneyPatchGraphTopology.Path021.not_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.Path021.not_necessary

/-- info: 'Max.WhitneyPatchGraphTopology.Path021.repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.Path021.repaired

/-- info: 'Max.WhitneyPatchGraphTopology.Tree.earlierNeighbors_iff_unique_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.Tree.earlierNeighbors_iff_unique_top

/-- info: 'Max.WhitneyPatchGraphTopology.Tree.scan_iff_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.Tree.scan_iff_tops

/-- info: 'Max.WhitneyPatchGraphTopology.Tree.admitted_glued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchGraphTopology.Tree.admitted_glued
