import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentProtect

/-! # Removing compact regions with only ordinary spatial folds

A single resolution and transport allowance suffice across a compact set
disjoint from the old poles and higher degeneracies. The same estimate
holds on an open neighborhood. The level can depend on the original
array, compact set and clearance, and is not bounded here by site count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCompact

open Resolution.BranchCuspImplicit RayMomentProtect RayMomentAxis
open RayExposeExtend Metric Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {r : ℝ} {S T : Set Space}

theorem mono (sub : S ⊆ T) (h : Protect p q r T) : Protect p q r S := by
  obtain ⟨V,op,ts,u⟩ := h
  exact ⟨V,op,sub.trans ts,u⟩

theorem join (a : Protect p q r S) (b : Protect p q r T) : Protect p q r (S ∪ T) := by
  obtain ⟨U,op,sub,ε,ep,L,sa⟩ := a
  obtain ⟨V,openV,tv,δ,dp,K,sb⟩ := b
  refine ⟨U ∪ V,op.union openV,union_subset_union sub tv,
    min ε δ,lt_min ep dp,max L K,?_⟩
  filter_upwards [sa,sb] with t h g
  intro m l inst P Q A f ext small y hy gap crit k high
  obtain ⟨left,right⟩ := max_le_iff.mp high
  obtain ⟨u,v⟩ := lt_min_iff.mp small
  rcases hy with a|b
  · exact h _ _ P Q A f ext u y a gap crit k left
  exact g _ _ P Q A f ext v y b gap crit k right

def bad (p : Fin n → Space) (q : Fin n → ℝ) :=
  {x | (∃ i, x = p i) ∨ ((J p q x).det = 0 ∧ ¬ ∃ e, Ordinary p q x e)}

theorem protect (compact : IsCompact S) (good : ∀ x ∈ S, x ∉ bad p q) (rp : 0 < r) :
    Protect p q r S := by
  refine compact.induction_on ?_ (fun _ _ => mono) (fun _ _ => join) ?_
  · exact ⟨∅,isOpen_empty,Subset.rfl,1,one_pos,0,Eventually.of_forall
      fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h⟩
  intro x hx
  have off (i) : x ≠ p i := fun e => good x hx (Or.inl ⟨i,e⟩)
  have h : ∃ ρ > 0, Protect p q r (ball x ρ) := by
    by_cases det : (J p q x).det = 0
    · obtain ⟨e,ord⟩ := by_contra fun no => good x hx (Or.inr ⟨det,no⟩)
      exact ordinary ord rp
    exact regular off det rp
  obtain ⟨ρ,pos,localH⟩ := h
  exact ⟨ball x ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pos),localH⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCompact
