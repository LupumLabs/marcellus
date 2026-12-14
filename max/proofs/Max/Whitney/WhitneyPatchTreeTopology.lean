import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Patch graphs with one seam per nonzero patch: seam `j` joins patch `j.succ` to `parent j`.
An edge satisfies running intersection when the patches containing it induce a connected set.
`Rooted` asks every parent to precede its child, so the seams form a tree rooted at patch `0`.
Under `Rooted`, the checker decides running intersection by counting tops in one pass. -/

namespace Max.WhitneyPatchTreeTopology

set_option autoImplicit false

variable {n : ℕ} (parent : Fin n → Fin (n + 1))

/-- The undirected patch graph with one arc per seam, for an arbitrary seam map. -/
def tree : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b => ∃ j, a = j.succ ∧ b = parent j

theorem tree_adj {a b : Fin (n + 1)} : (tree parent).Adj a b ↔
    a ≠ b ∧ ((∃ j, a = j.succ ∧ b = parent j) ∨ ∃ j, b = j.succ ∧ a = parent j) :=
  SimpleGraph.fromRel_adj _ a b

/-- Any two members of `s` are joined by a path of seams inside `s`. The empty set qualifies. -/
def Subtree (s : Set (Fin (n + 1))) : Prop := ((tree parent).induce s).Preconnected

/-- Every edge occupies a connected set of patches. -/
def RunningIntersection {E : Type*} (active : Fin (n + 1) → Set E)
    (parent : Fin n → Fin (n + 1)) : Prop :=
  ∀ e, Subtree parent {i | e ∈ active i}

/-- The parent array the checker admits: each parent index is below its child index. -/
def Rooted : Prop := ∀ j, parent j < j.succ

instance : Decidable (Rooted parent) := inferInstanceAs (Decidable (∀ j, parent j < j.succ))

theorem castSucc_rooted : Rooted (Fin.castSucc (n := n)) := fun _ => Fin.castSucc_lt_succ

/-- The topology the checker admits: a rooted parent array with connected edge occurrences. -/
structure Admitted {E : Type*} (active : Fin (n + 1) → Set E) (parent : Fin n → Fin (n + 1)) :
    Prop where
  rooted : Rooted parent
  running : RunningIntersection active parent

/-- A member of `s` that is the root or whose parent lies outside `s`. -/
def IsTop (s : Set (Fin (n + 1))) (i : Fin (n + 1)) : Prop :=
  i ∈ s ∧ ∀ j, i = j.succ → parent j ∉ s

/-- The checker's test at one index of an occurrence word. -/
def top (occurs : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.cases (occurs 0) fun j => occurs j.succ && !occurs (parent j)

theorem top_iff (occurs : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    top parent occurs i = true ↔ IsTop parent {i | occurs i = true} i := by
  cases i using Fin.cases with
  | zero => simp [top, IsTop, (Fin.succ_ne_zero _).symm]
  | succ j => simp [top, IsTop, Fin.succ_inj]

variable {parent} {s : Set (Fin (n + 1))}

/-- One step from a patch to its parent inside `s`. -/
private def Up (parent : Fin n → Fin (n + 1)) (s : Set (Fin (n + 1))) (a b : Fin (n + 1)) :
    Prop :=
  b ∈ s ∧ ∃ j, a = j.succ ∧ b = parent j

/-- Climbing to a top is deterministic, so a child and its retained parent reach the same tops. -/
private theorem climb_parent {t : Fin (n + 1)} (ht : IsTop parent s t) {j : Fin n}
    (hp : parent j ∈ s) :
    Relation.ReflTransGen (Up parent s) j.succ t ↔
      Relation.ReflTransGen (Up parent s) (parent j) t := by
  constructor
  · intro climb
    rcases climb.cases_head with rfl | ⟨d, ⟨-, k, hk, rfl⟩, rest⟩
    · exact (ht.2 j rfl hp).elim
    · obtain rfl := Fin.succ_inj.mp hk
      exact rest
  · exact Relation.ReflTransGen.head ⟨hp, j, rfl, rfl⟩

/-- A connected occurrence set has at most one top, for any parent function. -/
theorem top_unique (sub : Subtree parent s) {t t' : Fin (n + 1)}
    (ht : IsTop parent s t) (ht' : IsTop parent s t') : t = t' := by
  have climb (v : s) (path : Relation.ReflTransGen ((tree parent).induce s).Adj ⟨t, ht.1⟩ v) :
      Relation.ReflTransGen (Up parent s) v.1 t := by
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w _ adj ih =>
      obtain ⟨u, hu⟩ := u
      obtain ⟨w, hw⟩ := w
      have adj : (tree parent).Adj u w := adj
      rcases (tree_adj parent).mp adj with ⟨-, ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩⟩
      · exact (climb_parent ht hw).mp ih
      · exact (climb_parent ht hu).mpr ih
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (sub ⟨t, ht.1⟩ ⟨t', ht'.1⟩)
  rcases (climb _ path).cases_head with same | ⟨d, ⟨hd, j, rfl, rfl⟩, -⟩
  · exact same.symm
  · exact (ht'.2 j rfl hd).elim

/-- Under rooted parents, every member of `s` reaches a top inside `s`. -/
theorem reaches_top (rooted : Rooted parent) (i : Fin (n + 1)) (hi : i ∈ s) :
    ∃ t, ∃ ht : IsTop parent s t,
      ((tree parent).induce s).Reachable ⟨i, hi⟩ ⟨t, ht.1⟩ := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_cases ht : IsTop parent s i
    · exact ⟨i, ht, SimpleGraph.Reachable.refl _⟩
    simp only [IsTop, hi, true_and, not_forall, not_not] at ht
    obtain ⟨j, rfl, hp⟩ := ht
    obtain ⟨t, ht, path⟩ := ih (parent j) (rooted j) hp
    have adj : ((tree parent).induce s).Adj ⟨j.succ, hi⟩ ⟨parent j, hp⟩ :=
      (tree_adj parent).mpr ⟨(rooted j).ne', Or.inl ⟨j, rfl, rfl⟩⟩
    exact ⟨t, ht, adj.reachable.trans path⟩

/-- On a rooted tree, a set is connected or empty exactly when it has at most one top. -/
theorem subtree_iff_unique_top (rooted : Rooted parent) (s : Set (Fin (n + 1))) :
    Subtree parent s ↔ ∀ t t', IsTop parent s t → IsTop parent s t' → t = t' := by
  refine ⟨fun sub t t' ht ht' => top_unique sub ht ht', fun unique u v => ?_⟩
  obtain ⟨t, ht, hu⟩ := reaches_top rooted u.1 u.2
  obtain ⟨t', ht', hv⟩ := reaches_top rooted v.1 v.2
  obtain rfl := unique t t' ht ht'
  exact hu.trans hv.symm

/-- The one-pass scan: an occurrence word is accepted when it has at most one top. -/
theorem subtree_iff_tops (rooted : Rooted parent) (occurs : Fin (n + 1) → Bool) :
    Subtree parent {i | occurs i = true} ↔
      (Finset.univ.filter fun i => top parent occurs i = true).card ≤ 1 := by
  rw [subtree_iff_unique_top rooted, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, top_iff]
  exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩

/-- When each word records actual membership, accepting every edge is running intersection. -/
theorem runningIntersection_iff_tops {E : Type*} (active : Fin (n + 1) → Set E)
    (rooted : Rooted parent) (words : E → Fin (n + 1) → Bool)
    (membership : ∀ e i, words e i = true ↔ e ∈ active i) :
    RunningIntersection active parent ↔
      ∀ e, (Finset.univ.filter fun i => top parent (words e) i = true).card ≤ 1 := by
  refine forall_congr' fun e => ?_
  rw [← subtree_iff_tops rooted,
    show {i | e ∈ active i} = {i | words e i = true} from Set.ext fun i => (membership e i).symm]

/-- A rooted parent array and an accepted scan of every edge word admit the topology. -/
theorem Admitted.of_tops {E : Type*} {active : Fin (n + 1) → Set E} (rooted : Rooted parent)
    (words : E → Fin (n + 1) → Bool) (membership : ∀ e i, words e i = true ↔ e ∈ active i)
    (accepted : ∀ e, (Finset.univ.filter fun i => top parent (words e) i = true).card ≤ 1) :
    Admitted active parent :=
  ⟨rooted, (runningIntersection_iff_tops active rooted words membership).mpr accepted⟩

namespace Siblings

/-- Two leaves below the root. -/
def fork : Fin 2 → Fin 3 := fun _ => 0

/-- An edge on both leaves but not on the root has two tops, so its copies are not joined. -/
theorem rejected : ¬ Subtree fork {i : Fin 3 | (i != 0) = true} := by
  rw [subtree_iff_tops (parent := fork) (occurs := fun i => i != 0) fun j => Fin.succ_pos j]
  decide

end Siblings

namespace Cycle

/-- Patches `1, 2, 3` have parents `2, 3, 1`, leaving patch `0` isolated. -/
def parents : Fin 3 → Fin 4 := fun j => ⟨(j.val + 1) % 3 + 1, by omega⟩

theorem not_rooted : ¬ Rooted parents := by decide

/-- An edge on patches `1, 2, 3` still occupies a connected set, so running intersection does
not imply `Rooted`. -/
theorem subtree : Subtree parents {i | i ≠ 0} := by
  have adj : ∀ u v : Fin 4, u ≠ 0 → v ≠ 0 → u ≠ v → (tree parents).Adj u v := by
    simp only [tree_adj]
    decide
  intro u v
  by_cases same : u = v
  · exact same ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (adj u.1 v.1 u.2 v.2 fun h => same (Subtype.ext h))

end Cycle
end Max.WhitneyPatchTreeTopology

/-- info: 'Max.WhitneyPatchTreeTopology.subtree_iff_unique_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.subtree_iff_unique_top

/-- info: 'Max.WhitneyPatchTreeTopology.subtree_iff_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.subtree_iff_tops

/-- info: 'Max.WhitneyPatchTreeTopology.runningIntersection_iff_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.runningIntersection_iff_tops

/-- info: 'Max.WhitneyPatchTreeTopology.Siblings.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.Siblings.rejected

/-- info: 'Max.WhitneyPatchTreeTopology.Admitted.of_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.Admitted.of_tops

/-- info: 'Max.WhitneyPatchTreeTopology.Cycle.not_rooted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.Cycle.not_rooted

/-- info: 'Max.WhitneyPatchTreeTopology.Cycle.subtree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeTopology.Cycle.subtree
