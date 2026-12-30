import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions

/-! # Repeated removal for patterns that can disappear

Membership at a label may require the presence of several other
objects. Removing objects may destroy such incidences. It must
never create a new one. The whole cost of a label is still paid
at most once.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPatterns

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {α β : Type*}

def Dense (P : β → Finset α → α → Prop) (k : β → ℕ) (S : Finset α) :=
  ∀ b, ∀ e ∈ S, P b S e → k b < (S.filter (P b S)).card

theorem price (P : β → Finset α → α → Prop)
    (mono : ∀ b, ∀ T S : Finset α, T ⊆ S → ∀ e, P b T e → P b S e)
    (k : β → ℕ) (S : Finset α) (A : Finset β)
    (cover : ∀ b, ∀ e ∈ S, P b S e → b ∈ A) :
    ∃ F ⊆ S, Dense P k F ∧ S.card ≤ F.card + ∑ b ∈ A, k b := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    by_cases h : Dense P k S
    · exact ⟨S,Subset.rfl,h,Nat.le_add_right ..⟩
    unfold Dense at h
    push Not at h
    obtain ⟨a,x,hx,hit,small⟩ := h
    have ha := cover _ _ hx hit
    let T := S.filter fun y => ¬P a S y
    have sub : T ⊆ S := filter_subset _ _
    have left (b) (y) (hy : y ∈ T) (hb : P b T y) : b ∈ A.erase a := by
      obtain ⟨ys,no⟩ := mem_filter.mp hy
      have high := mono b _ _ sub y hb
      exact mem_erase.mpr ⟨fun e => no (e ▸ high),cover _ _ ys high⟩
    obtain ⟨F,ft,ok,pay⟩ := ih _ (erase_ssubset ha) T left
    refine ⟨F,ft.trans sub,ok,?_⟩
    have e : (S.filter (P a S)).card + T.card = S.card := card_filter_add_card_filter_not _
    rw [← A.sum_erase_add k ha]
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPatterns
