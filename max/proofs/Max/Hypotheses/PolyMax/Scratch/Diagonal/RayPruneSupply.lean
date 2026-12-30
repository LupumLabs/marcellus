import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSparse

/-! # A supply of simultaneous transfers from any neighbor rule

Choose one recipient for each label, avoiding that label itself.
A largest set pointing into its complement has at least a third
of all labels. Indeed its forward image costs at most its size,
and the remaining labels mapping into the set give another
admissible set. This works even for nearest-neighbor ties.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSupply

open RayPruneOffer Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {f : Fin n → Fin n} {D : Finset (Fin n)}

theorem supply (no : ∀ i, f i ≠ i) :
    ∃ D, Safe f D ∧ n ≤ 3*D.card := by
  let C := (univ : Finset (Finset (Fin n))).filter (Safe f)
  have empty : (∅ : Finset (Fin n)) ∈ C :=
    mem_filter.mpr ⟨mem_univ _,fun _ hx => (notMem_empty _ hx).elim⟩
  obtain ⟨D,hD,high⟩ := exists_max_image C card ⟨_,empty⟩
  have good := (mem_filter.mp hD).2
  have max (U) (hu : Safe f U) := high U (mem_filter.mpr ⟨mem_univ _,hu⟩)
  let A := univ.filter fun i => i ∉ D ∧ f i ∈ D
  have af : Safe f A := fun i h h' => (mem_filter.mp h').2.1 (mem_filter.mp h).2.2
  have sub : univ ⊆ D ∪ A ∪ D.image f := by
    intro i _
    by_contra out
    rw [mem_union,mem_union] at out
    have ni : i ∉ D := fun h => out (Or.inl (Or.inl h))
    have nf : f i ∉ D := fun h =>
      out (Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _,ni,h⟩)))
    have g : Safe f (insert i D) := by
      intro j hj ej
      rcases mem_insert.mp hj with rfl|hj
      · exact (mem_insert.mp ej).elim (no j) nf
      rcases mem_insert.mp ej with eq|v
      · exact out (Or.inr (mem_image.mpr ⟨j,hj,eq⟩))
      exact good j hj v
    have too := max _ g
    rw [card_insert_of_notMem ni] at too
    omega
  have bound := (card_le_card sub).trans (card_union_le ..)
  rw [card_univ,Fintype.card_fin] at bound
  have first := max A af
  have next := card_union_le D A
  have last := card_image_le (s := D) (f := f)
  exact ⟨D,good,by omega⟩

theorem nearest (p : Fin n → Space) (hn : 2 ≤ n) :
    ∃ f : Fin n → Fin n, ∃ D, Safe f D ∧ n ≤ 3*D.card ∧
      ∀ i, f i ≠ i ∧ ∀ j, j ≠ i → dist (p i) (p (f i)) ≤ dist (p i) (p j) := by
  have plenty (i : Fin n) : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  choose g inside less using fun i : Fin n =>
    exists_min_image (univ.erase i) (fun j => dist (p i) (p j)) (plenty i)
  have no (i) : g i ≠ i := (mem_erase.mp (inside i)).1
  obtain ⟨D,ok,big⟩ := supply no
  exact ⟨g,D,ok,big,fun i => ⟨no i,fun j ne => less i j (mem_erase.mpr ⟨ne,mem_univ _⟩)⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSupply
