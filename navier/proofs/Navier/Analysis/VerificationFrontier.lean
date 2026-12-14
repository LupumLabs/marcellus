import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Defs

/-!
# Verification frontiers for import graphs

An edge goes from a consumer to a dependency. A path includes its endpoints
and may have length zero. The two snapshots use the same names but can have
different vertex sets. Each graph must include both endpoints of every edge.

The model accounts only for the supplied edges and changes. It makes no
assumption that an implementation has discovered every build input.
-/

namespace Navier.Analysis.Verification

open Relation

set_option autoImplicit false

structure Snapshot (V : Type*) where
  nodes : Set V
  imports : V → V → Prop
  closed : ∀ {x y}, imports x y → x ∈ nodes ∧ y ∈ nodes

namespace Snapshot

variable {V : Type*} (g : Snapshot V) (changed : Set V)

/-- Exactly the nodes that reach a changed node present in this snapshot. -/
def affected : Set V :=
  {x | ∃ y ∈ g.nodes, y ∈ changed ∧ ReflTransGen g.imports x y}

/-- Every change of membership or of direct dependencies is flagged.
Other changes, such as edits that preserve imports, may also be flagged. -/
def agreeOutside (old new : Snapshot V) (changed : Set V) : Prop :=
  ∀ x, x ∉ changed → (x ∈ old.nodes ↔ x ∈ new.nodes) ∧
    ∀ y, old.imports x y ↔ new.imports x y

section Transfer

variable {old new : Snapshot V} {changed : Set V} {x : V}

/-- Copy a path up to the first changed node, which may precede its old endpoint. -/
private theorem transfer (edges : ∀ x, x ∉ changed → ∀ y, old.imports x y → new.imports x y)
    (hx : x ∈ old.affected changed) (keep : x ∈ new.nodes) : x ∈ new.affected changed := by
  obtain ⟨y, _, hy, path⟩ := hx
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨y, keep, hy, .refl⟩
  | @head a c edge _ ih =>
    by_cases ha : a ∈ changed
    · exact ⟨a, keep, ha, .refl⟩
    have e := edges a ha c edge
    obtain ⟨z, hz, flag, path⟩ := ih (new.closed e).2
    exact ⟨z, hz, flag, path.head e⟩

/-- Invariance on surviving names requires no acyclicity or topological order. -/
theorem affected_retained (agree : old.agreeOutside new changed)
    (before : x ∈ old.nodes) (after : x ∈ new.nodes) :
    x ∈ old.affected changed ↔ x ∈ new.affected changed :=
  ⟨fun h => transfer (fun a ha b => ((agree a ha).2 b).mp) h after,
   fun h => transfer (fun a ha b => ((agree a ha).2 b).mpr) h before⟩

/-- Restrict the old closure to surviving names and include every addition. -/
theorem affected_update (agree : old.agreeOutside new changed) :
    new.affected changed = (old.affected changed ∩ new.nodes) ∪ (new.nodes \ old.nodes) := by
  ext x
  constructor
  · intro hx
    have present : x ∈ new.nodes := by
      obtain ⟨y, hy, _, path⟩ := hx
      rcases path.cases_head with rfl | ⟨z, edge, _⟩
      · exact hy
      · exact (new.closed edge).1
    by_cases before : x ∈ old.nodes
    · exact Or.inl ⟨(affected_retained agree before present).mpr hx, present⟩
    · exact Or.inr ⟨present, before⟩
  · rintro (⟨hx, present⟩ | ⟨present, added⟩)
    · exact transfer (fun a ha b => ((agree a ha).2 b).mp) hx present
    · refine ⟨x, present, ?_, .refl⟩
      by_contra unchanged
      exact added ((agree x unchanged).1.mpr present)

end Transfer

/-- Retain affected nodes with no affected direct importer. -/
def frontier : Set V :=
  {x ∈ g.affected changed | ¬ ∃ y ∈ g.affected changed, g.imports y x}

/-- Every affected node occurs in the dependency closure of some target. -/
def covers (targets : Set V) : Prop :=
  ∀ x ∈ g.affected changed, ∃ y ∈ targets, ReflTransGen g.imports y x

/-- Well-founded induction follows the reverse walk from a node to its importers. -/
theorem frontier_covers (wf : WellFounded g.imports) :
    g.covers changed (g.frontier changed) := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    by_cases step : ∃ y ∈ g.affected changed, g.imports y x
    · obtain ⟨y, hy, edge⟩ := step
      obtain ⟨z, hz, path⟩ := ih y edge hy
      exact ⟨z, hz, path.tail edge⟩
    · exact ⟨x, ⟨hx, step⟩, .refl⟩

/-- Even allowing extra targets outside the affected set cannot replace
a frontier node. A nonempty path to it would end at an affected importer. -/
theorem frontier_necessary {targets : Set V} (cover : g.covers changed targets) :
    g.frontier changed ⊆ targets := by
  rintro x ⟨hx, stop⟩
  obtain ⟨y, hy, path⟩ := cover x hx
  rcases path.cases_tail with rfl | ⟨z, _, edge⟩
  · exact hy
  · obtain ⟨w, hw, flag, rest⟩ := hx
    exact (stop ⟨z, ⟨w, hw, flag, rest.head edge⟩, edge⟩).elim

/-- The frontier is least by inclusion among all covers using affected nodes. -/
theorem frontier_least (wf : WellFounded g.imports) :
    IsLeast {targets | targets ⊆ g.affected changed ∧ g.covers changed targets}
      (g.frontier changed) :=
  ⟨⟨fun _ hx => hx.1, g.frontier_covers changed wf⟩,
    fun _ h => g.frontier_necessary changed h.2⟩

/-- Only the snapshot needs to be finite. The universe of possible module
names can be infinite. A cycle is a nonempty import path back to its start. -/
theorem frontier_least_of_finite [Finite g.nodes]
    (acyclic : ∀ x, ¬ TransGen g.imports x x) :
    IsLeast {targets | targets ⊆ g.affected changed ∧ g.covers changed targets}
      (g.frontier changed) := by
  let step (x y : g.nodes) := TransGen g.imports x.val y.val
  haveI : IsTrans g.nodes step := ⟨fun _ _ _ h k => TransGen.trans h k⟩
  haveI : Std.Irrefl step := ⟨fun x => acyclic x.val⟩
  have acc (x : g.nodes) : Acc g.imports x.val := by
    induction x using (Finite.wellFounded_of_trans_of_irrefl step).induction with
    | h x ih =>
      exact Acc.intro _ fun y e => ih ⟨y, (g.closed e).1⟩ (.single e)
  exact g.frontier_least changed ⟨fun _ => Acc.intro _ fun y e => acc ⟨y, (g.closed e).1⟩⟩

end Snapshot
end Navier.Analysis.Verification

/-- info: 'Navier.Analysis.Verification.Snapshot.affected_retained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.affected_retained

/-- info: 'Navier.Analysis.Verification.Snapshot.affected_update' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.affected_update

/-- info: 'Navier.Analysis.Verification.Snapshot.frontier_covers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.frontier_covers

/-- info: 'Navier.Analysis.Verification.Snapshot.frontier_necessary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.frontier_necessary

/-- info: 'Navier.Analysis.Verification.Snapshot.frontier_least' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.frontier_least

/-- info: 'Navier.Analysis.Verification.Snapshot.frontier_least_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Verification.Snapshot.frontier_least_of_finite
