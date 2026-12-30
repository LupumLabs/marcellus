import Max.Hypotheses.PolyMax.LocalDegree

/-! # Match finite labels on each connected component of a compact space

A signed balance on clopen sets already detects every component on a
finite list of labels. This uses compact Hausdorff separation, with no
path connectivity or local regularity of the compact space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageBalance

open Index Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Fintype ι] {f : ι → X} {d : ι → ℝ}

theorem select (f : ι → X) (C : Set X) :
    ∃ U : Set X, IsClopen U ∧ ∀ i, f i ∈ U ↔ connectedComponent (f i) = C := by
  by_cases yes : ∃ x, connectedComponent x = C
  · obtain ⟨x,rfl⟩ := yes
    have one (i) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧
        (f i ∈ V → f i ∈ connectedComponent x) := by
      by_cases inside : f i ∈ connectedComponent x
      · exact ⟨univ,isClopen_univ,mem_univ _,fun _ => inside⟩
      rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at inside
      obtain ⟨V,miss⟩ := not_forall.mp inside
      exact ⟨V,V.property.1,V.property.2,fun enter => (miss enter).elim⟩
    choose V op live compact using one
    refine ⟨⋂ i, V i,isClopen_iInter_of_finite op,fun i => ?_⟩
    rw [connectedComponent_eq_iff_mem,mem_iInter]
    exact ⟨fun h => compact i (h i),fun h j => (op j).connectedComponent_subset (live j) h⟩
  exact ⟨∅,isClopen_empty,fun i => iff_of_false (notMem_empty _) fun e => yes ⟨f i,e⟩⟩

def Balanced (f : ι → X) (d : ι → ℝ) : Prop :=
  ∀ U : Set X, IsClopen U →
    ∑ i ∈ Finset.univ.filter (fun i => f i ∈ U), orientation (d i) = 0

theorem equal (h : Balanced f d) (C : Set X) :
    Fintype.card {i : {i // 0 < d i} // connectedComponent (f i.val) = C} =
      Fintype.card {i : {i // d i < 0} // connectedComponent (f i.val) = C} := by
  obtain ⟨U,op,mem⟩ := select f C
  have sum := h U op
  simp only [orientation,Finset.sum_sub_distrib,Finset.sum_boole,Finset.filter_filter,mem] at sum
  let Q := fun i => connectedComponent (f i) = C
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => 0 < d i) Q),
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => d i < 0) Q),
    Fintype.card_subtype,Fintype.card_subtype]
  have eq := sub_eq_zero.mp sum
  simp only [Q,and_comm] at eq ⊢
  exact_mod_cast eq

theorem match_all (h : Balanced f d) (nz : ∀ i, d i ≠ 0) :
    ∃ (k : ℕ) (a b : Fin k → ι), Fintype.card ι = 2*k ∧ Function.Injective a ∧
      Function.Injective b ∧ ∀ i, 0 < d (a i) ∧ d (b i) < 0 ∧
        f (b i) ∈ connectedComponent (f (a i)) := by
  let P := fun i => 0 < d i
  let N := fun i => d i < 0
  let A := fun i : Subtype P => connectedComponent (f i.val)
  let B := fun i : Subtype N => connectedComponent (f i.val)
  let e (C) : {i // A i = C} ≃ {i // B i = C} := Fintype.equivOfCardEq (equal h C)
  let g := Equiv.ofFiberEquiv (f := A) (g := B) e
  let u := (Fintype.equivFin (Subtype P)).symm
  refine ⟨_,fun l => (u l).val,fun l => (g (u l)).val,?_,
    Subtype.val_injective.comp u.injective,
    Subtype.val_injective.comp (g.injective.comp u.injective),fun l =>
      ⟨(u l).property,(g (u l)).property,
        connectedComponent_eq_iff_mem.mp (Equiv.ofFiberEquiv_map e (u l))⟩⟩
  have split : Fintype.card (Subtype P) + Fintype.card (Subtype N) = Fintype.card ι := by
    have same : Finset.univ.filter N = Finset.univ.filter (fun i => ¬ P i) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,P,N,not_lt]
      exact ⟨fun h => h.le,fun h => h.lt_of_ne (nz i)⟩
    rw [Fintype.card_subtype,Fintype.card_subtype,same,
      Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have eq := Fintype.card_congr g
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageBalance
