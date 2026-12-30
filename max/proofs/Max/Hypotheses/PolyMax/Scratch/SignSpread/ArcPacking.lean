import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Keep the prescribed row in a simultaneous selection

A maximal separated subset containing an anchor covers all the input
rows by its conflict sets. The statement allows overlapping sets and
uses the same budget for every chosen row.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcPacking

open Finset

set_option autoImplicit false
noncomputable section


variable {α : Type*} {T : Finset α} {x : α} {k : ℕ}

theorem pack (hx : x ∈ T) (block : α → Finset α)
    (self : ∀ y ∈ T, y ∈ block y)
    (sym : ∀ y ∈ T, ∀ z ∈ T, z ∈ block y → y ∈ block z)
    (cost : ∀ y ∈ T, (block y).card ≤ k) :
    ∃ U ⊆ T, x ∈ U ∧ T.card ≤ U.card*k ∧
      ∀ y ∈ U, ∀ z ∈ U, z ∈ block y → y = z := by
  classical
  let good (U : Finset α) := x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, z ∈ block y → y = z
  let family := T.powerset.filter good
  have seed : {x} ∈ family := by
    simp [family,good,hx]
  obtain ⟨U,hU,max⟩ := family.exists_max_image card ⟨_,seed⟩
  obtain ⟨ht,hxU,ind⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp ht
  refine ⟨U,sub,hxU,?_,ind⟩
  have cover : T ⊆ U.biUnion block := by
    intro z hz
    by_contra miss
    have empty (y) (hy : y ∈ U) : z ∉ block y :=
      fun e => miss (mem_biUnion.mpr ⟨y,hy,e⟩)
    have fresh : z ∉ U := fun h => empty z h (self z hz)
    have more : insert z U ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz sub),
        mem_insert_of_mem hxU,?_⟩
      intro a ha b hb h
      rcases mem_insert.mp ha with rfl|ma <;> rcases mem_insert.mp hb with rfl|mb
      · rfl
      · exact (empty _ mb (sym _ hz _ (sub mb) h)).elim
      · exact (empty _ ma h).elim
      exact ind _ ma _ mb h
    exact (card_lt_card (ssubset_insert fresh)).not_ge (max _ more)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _y ∈ U, k := sum_le_sum fun y hy => cost _ (sub hy)
    _ = _ := by simp

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcPacking
