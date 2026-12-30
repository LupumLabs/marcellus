import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOdds

/-! # Average indicators of distinct original positions

There is one vote per start per successful batch. Probe multiplicity,
anchor multiplicity and successful choices of a pivot do not enter.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVote

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {α β : Type*} {B : Finset α} {X Y : Finset β} {D : ℕ}

theorem swap (B : Finset α) (X : Finset β) (P : α → β → Prop) :
    ∑ x ∈ X, (B.filter (fun b => P b x)).card =
      ∑ b ∈ B, (X.filter (P b)).card := by
  have eq (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i ∈ s, if p i then (1 : ℕ) else 0 := by
    simp
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp

theorem select (non : B.Nonempty) (inc : X ⊆ Y) (P : α → β → Prop)
    (freq : ∀ x ∈ X, B.card ≤ D*(B.filter fun b => P b x).card) :
    ∃ b ∈ B, X.card ≤ D*(Y.filter (P b)).card := by
  have h : ∑ _x ∈ X, B.card ≤ ∑ x ∈ X, D*(B.filter fun b => P b x).card :=
    sum_le_sum freq
  rw [sum_const,nsmul_eq_mul,← mul_sum,swap,mul_sum] at h
  apply exists_le_of_sum_le non
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact h.trans (sum_le_sum fun b _ => Nat.mul_le_mul_left _ (card_le_card
    (filter_subset_filter _ inc)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVote
