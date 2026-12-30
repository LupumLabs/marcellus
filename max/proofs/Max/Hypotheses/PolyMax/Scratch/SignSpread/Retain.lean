import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Simultaneous local occupancy by deleting sparse classes

A row has one class per column. Delete a whole small class, tracking
the column together with its class so that the same cost cannot be
charged twice. Every surviving row then has many companions in every
column, all drawn from the same surviving set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Retain

open Finset

set_option autoImplicit false
noncomputable section

variable {X I Y : Type*}
open scoped Classical

def codes (f : I → X → Y) (L : Finset I) (T : Finset X) : Finset (I × Y) :=
  L.biUnion fun i => {i} ×ˢ T.image (f i)

theorem mem {f : I → X → Y} {L : Finset I} {T : Finset X} {i : I} {y : Y} :
    (i,y) ∈ codes f L T ↔ i ∈ L ∧ ∃ x ∈ T, f i x = y := by
  simp [codes]

theorem price (f : I → X → Y) (L : Finset I) (T : Finset X) (M : ℕ)
    (le : ∀ i ∈ L, (T.image (f i)).card ≤ M) : (codes f L T).card ≤ M * L.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ L, M := sum_le_sum fun i hi => by
      rw [card_product,card_singleton,one_mul]
      exact le i hi
    _ = _ := by simp [Nat.mul_comm]

theorem retain (f : I → X → Y) (L : Finset I) (k : ℕ) (T : Finset X) :
    ∃ U ⊆ T, T.card ≤ U.card + k*(codes f L T).card ∧
      ∀ x ∈ U, ∀ i ∈ L, k < (U.filter fun y => f i y = f i x).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ x ∈ T, ∀ i ∈ L, k < (T.filter fun y => f i y = f i x).card
    · exact ⟨T,Subset.rfl,Nat.le_add_right _ _,h⟩
    push Not at h
    obtain ⟨x,hx,i,hi,small⟩ := h
    let B := T.filter fun y => f i y = f i x
    let A := T \ B
    have sub : A ⊆ T := sdiff_subset
    have ss : A ⊂ T := ⟨sub,fun le => (mem_sdiff.mp (le hx)).2 (mem_filter.mpr ⟨hx,rfl⟩)⟩
    obtain ⟨U,inc,cost,done⟩ := ih A ss
    have cs : codes f L A ⊂ codes f L T := by
      constructor
      · rintro ⟨j,y⟩ h
        obtain ⟨hj,z,hz,eq⟩ := mem.mp h
        exact mem.mpr ⟨hj,z,sub hz,eq⟩
      intro le
      obtain ⟨_,y,hy,eq⟩ := mem.mp (le (mem.mpr ⟨hi,x,hx,rfl⟩))
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact b (mem_filter.mpr ⟨a,eq⟩)
    have step := Nat.mul_le_mul_left k (card_lt_card cs)
    rw [Nat.mul_succ] at step
    have bound : T.card ≤ A.card + B.card := card_le_card_sdiff_add_card
    change B.card ≤ k at small
    exact ⟨U,inc.trans sub,by omega,done⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Retain
