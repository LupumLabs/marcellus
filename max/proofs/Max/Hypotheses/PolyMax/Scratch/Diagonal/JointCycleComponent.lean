import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleFlux

/-! # One edge for each actual component that meets an endpoint

The compact transfer may have components disjoint from both
end slices. The graph uses exactly those meeting either slice.
A mixed component has its two original signs as the two ends.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleComponent

open Electrostatics Set JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine
open JointCycleEnds JointCyclePairing JointMixedEnds JointMixedMinority JointWeakDeleteMerge
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {r : Ready p q} {d : Directed q i j} {T : Finset Space} {C : Set (ℝ × Space)}

def edge (r : Ready p q) (d : Directed q i j) (a : Plus p q i j) :=
  connectedComponentIn (surface p q (merge q i j)) (point r d a.val).val

theorem unique (r : Ready p q) (d : Directed q i j) :
    Function.Injective (fun e => (point r d e).val) := by
  have off (b : finalRoots p q i j) : b.val ≠ p i :=
    ((finish r d).mp (((after r d).zeros _).mp b.property)).1 i
  rintro (a|b|u) (c|e|v) h <;> simp [point] at h ⊢
  · exact h
  · exact h
  · exact off b h
  exact off e h.symm

theorem tip (r : Ready p q) (d : Directed q i j) (e : Ends p q i j) :
    Tip (surface p q (merge q i j)) (point r d e).val := by
  rcases e with a|b|u
  · exact JointMixedCoordinates.initial r _ (((before r).zeros _).mp a.property)
  · exact JointMixedCoordinates.terminal r d (x := b.val) (point r d (.inr (.inl b))).property
  exact JointMixedCoordinates.terminal r d (x := p i) (point r d (.inr (.inr u))).property

theorem first (r : Ready p q) (d : Directed q i j) (a : Plus p q i j) :
    (point r d a.val).val ∈ edge r d a := mem_connectedComponentIn (point r d a.val).property

theorem last (M : Matching r d) (a : Plus p q i j) :
    (point r d (M.partner a).val).val ∈ edge r d a := by
  rw [edge,connectedComponentIn_eq_image (point _ _ _).property]
  exact ⟨_,M.along a,rfl⟩

theorem only (M : Matching r d) (a : Plus p q i j) {e : Ends p q i j}
    (h : (point r d e).val ∈ edge r d a) : e = a.val ∨ e = (M.partner a).val := by
  let x := (point r d a.val).val
  let y := (point r d (M.partner a).val).val
  have ne : x ≠ y := by
    intro eq
    have bad := unique r d eq
    exact (M.partner a).property.not_ge (bad ▸ a.property.le)
  have cp : IsCompact (edge r d a) := by
    haveI := isCompact_iff_compactSpace.mp (JointMixedLocus.compact r d)
    rw [edge,connectedComponentIn_eq_image (point _ _ _).property]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have con : IsConnected (edge r d a) :=
    isConnected_connectedComponentIn_iff.mpr (point r d a.val).property
  have pair := JointMixedEnds.pair (JointMixedCoordinates.coords r d) ne (tip r d _)
    (tip r d _) (connectedComponentIn_subset ..) cp con (first r d a) (last M a)
  exact (pair.2.1 _ h (tip r d e)).imp (fun hx => unique r d hx) (fun hy => unique r d hy)

theorem forced (M N : Matching r d) (a : Plus p q i j) : M.partner a = N.partner a := by
  rcases only N a (last M a) with eq|eq
  · exact ((M.partner a).property.not_ge (eq.symm ▸ a.property.le)).elim
  exact Subtype.ext eq

theorem injective (r : Ready p q) (d : Directed q i j) :
    Function.Injective (edge r d) := by
  obtain ⟨M⟩ := exists_matching r d
  intro a b same
  rcases only M b (same ▸ first r d a : (point r d a.val).val ∈ edge r d b) with eq|eq
  · exact Subtype.ext eq
  exact ((M.partner b).property.not_ge (eq ▸ a.property.le)).elim

theorem present (r : Ready p q) (d : Directed q i j) (e : Ends p q i j) :
    ∃ a, (point r d e).val ∈ edge r d a := by
  obtain ⟨M⟩ := exists_matching r d
  rcases (JointCycleEnds.nonzero r d e).lt_or_gt with neg|pos
  · obtain ⟨a,ha⟩ := M.partner.surjective ⟨e,neg⟩
    exact ⟨a,by simpa only [ha] using last M a⟩
  exact ⟨⟨e,pos⟩,first r d ⟨e,pos⟩⟩

theorem covered (r : Ready p q) (d : Directed q i j) (mem : C ∈ mixed p q i j T) :
    ∃ a, edge r d a = C := by
  obtain ⟨x,_,_,_,link,rfl⟩ := (JointMixedMinority.member r d).mp mem
  let z : old p q := ⟨x,((before r).zeros _).mpr link.1⟩
  exact ⟨⟨.inl z,link.2.2.1⟩,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleComponent
