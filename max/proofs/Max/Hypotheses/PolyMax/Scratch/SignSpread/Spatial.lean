import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap

/-! # Counting distinct terminal positions across the whole rectangle

A physical point reached as a terminal fold remembers its label and
time, so it can be charged at most twice, even across all labels.
The resulting spatial set avoids the starting sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Spatial

open Finset Electrostatics Cube FoldCap EndMap

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}
  {L : Vertex n} {D : Finset (Space × Fin n)}

theorem fiber (data : Prepared.Data p q) {z : Space}
    (all : ∀ a ∈ D, ∃ t, Ends p q a.2 a.1 t z) : D.card ≤ 2 := by
  classical
  by_cases emp : D = ∅
  · simp [emp]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨t,first⟩ := all a ha
  have common (b) (hb : b ∈ D) : b.2 = a.2 ∧ Hits p q a.2 t b.1 := by
    obtain ⟨s,e⟩ := all b hb
    obtain ⟨l,rfl⟩ := from_end data e first
    exact ⟨l,l ▸ hit e⟩
  have mono : Set.InjOn Prod.fst (D : Set (Space × Fin n)) :=
    fun b hb c hc eq => Prod.ext eq ((common b hb).1.trans (common c hc).1.symm)
  rw [← card_image_of_injOn mono]
  apply capacity (i := a.2) (t := t) data
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact (common b hb).2

theorem count (data : Prepared.Data p q) (roots : ∀ x ∈ T, Equilibrium p q x)
    (all : ∀ x ∈ T, ∀ i ∈ L, ∃ t, Hits p q i t x) :
    ∃ P : Finset Space, T.card * L.card ≤ P.card * 2 ∧ Disjoint P T ∧
      ∀ z, z ∈ P ↔ ∃ x ∈ T, ∃ i ∈ L, ∃ t, Ends p q i x t z := by
  classical
  let I := T ×ˢ L
  have chooseEnd (a : Space × Fin n) (ha : a ∈ I) :
      ∃ t z, Ends p q a.2 a.1 t z := by
    obtain ⟨hx,hi⟩ := mem_product.mp ha
    obtain ⟨t,hit⟩ := all _ hx _ hi
    exact ⟨t,lift hit⟩
  choose! time f spec using chooseEnd
  let P := I.image f
  have covers (a) (ha : a ∈ I) : f a ∈ P := mem_image_of_mem f ha
  have iff (z) : z ∈ P ↔ ∃ x ∈ T, ∃ i ∈ L, ∃ t, Ends p q i x t z := by
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hi⟩ := mem_product.mp ha
      exact ⟨_,hx,_,hi,_,spec a ha⟩
    rintro ⟨x,hx,i,hi,t,e⟩
    have mem : (x,i) ∈ I := mem_product.mpr ⟨hx,hi⟩
    rw [(from_start data e (spec _ mem)).2]
    exact covers _ mem
  refine ⟨P,?_,?_,iff⟩
  · rw [← card_product]
    by_contra! small
    obtain ⟨z,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to covers small
    apply large.not_ge
    apply fiber (z := z) data
    intro a ha
    obtain ⟨inside,eq⟩ := mem_filter.mp ha
    exact ⟨time a,eq ▸ spec a inside⟩
  apply disjoint_left.mpr
  intro z hz ht
  obtain ⟨_,_,_,_,_,e⟩ := (iff z).mp hz
  exact Polar.nonzero data e.1 (roots z ht).2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Spatial
