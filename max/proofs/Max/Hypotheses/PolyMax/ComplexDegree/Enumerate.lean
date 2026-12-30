import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Basic

/-! # Finite lists partitioned by values of a projection -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

/-- Sum constant-size fibers, keeping the full iff for the exhaustion argument. -/
theorem enumerate {α β γ : Type} (A : Finset α) (m : ℕ) (mark : α → β)
    (proj : γ → β) (P : γ → Prop) (inj : Function.Injective mark)
    (pieces : ∀ i ∈ A, ∃ X : Finset γ, X.card = m ∧ ∀ z, z ∈ X ↔ proj z = mark i ∧ P z) :
    ∃ Y : Finset γ, Y.card = A.card * m ∧ ∀ z, z ∈ Y ↔ (∃ i ∈ A, proj z = mark i) ∧ P z := by
  classical
  choose! X size mem using pieces
  have sep : (A : Set α).PairwiseDisjoint X := by
    intro i hi k hk ne
    refine Finset.disjoint_left.mpr ?_
    intro z zi zk
    exact ne (inj (((mem i hi z).mp zi).1.symm.trans ((mem k hk z).mp zk).1))
  refine ⟨A.biUnion X, ?_, ?_⟩
  · rw [Finset.card_biUnion sep, Finset.sum_congr rfl size, Finset.sum_const, smul_eq_mul]
  intro z
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,zi⟩
    obtain ⟨e,p⟩ := (mem i hi z).mp zi
    exact ⟨⟨i,hi,e⟩,p⟩
  · rintro ⟨⟨i,hi,e⟩,p⟩
    exact ⟨i,hi,(mem i hi z).mpr ⟨e,p⟩⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
