import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPatterns

/-! # Repeated removal at low-incidence labels

A label can be charged only once. After deleting a batch, labels
that were originally crowded may become cheap. The largest surviving
family is independent of the deletion order.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPeel

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {α β : Type*} (p : β → α → Prop) (k : β → ℕ) (S : Finset α)

def DenseAt : Prop :=
  ∀ a, ∀ x ∈ S, p a x → k a < (S.filter (p a)).card

def core := S.filter fun x => ∃ F ⊆ S, DenseAt p k F ∧ x ∈ F

theorem subset : core p k S ⊆ S := filter_subset _ _

theorem largest {F : Finset α} (sub : F ⊆ S) (h : DenseAt p k F) : F ⊆ core p k S :=
  fun _ hx => mem_filter.mpr ⟨sub hx,F,sub,h,hx⟩

theorem dense : DenseAt p k (core p k S) := by
  intro a x hx hit
  obtain ⟨F,sub,h,f⟩ := (mem_filter.mp hx).2
  exact (h _ x f hit).trans_le (card_le_card (filter_subset_filter _ (largest p k S sub h)))

private theorem remainder (A : Finset β) (cover : ∀ a, ∀ x ∈ S, p a x → a ∈ A) :
    ∃ F ⊆ S, DenseAt p k F ∧ S.card ≤ F.card + ∑ a ∈ A, k a :=
  JointMixedPatterns.price (fun a _ x => p a x) (fun _ _ _ _ _ h => h) k S A cover

/-- All objects outside the largest dense subfamily, including objects
removed only after other deletions, fit within a single sum of capacities. -/
theorem count (A : Finset β) (cover : ∀ a, ∀ x ∈ S, p a x → a ∈ A) :
    S.card ≤ (core p k S).card + ∑ a ∈ A, k a := by
  obtain ⟨F,sub,h,pay⟩ := remainder p k S A cover
  exact pay.trans (Nat.add_le_add_right (card_le_card (largest p k S sub h)) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPeel
