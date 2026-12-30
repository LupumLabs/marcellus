import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleProfile
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalkCopies

/-! # Price the residual family directly in the units of K231 -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleComparison

open Electrostatics Level RaySurface Challenge
open JointWeakDeleteGeneric JointWeakDeleteTips JointMixedNetwork JointMixedStar
open JointMixedScales JointMixedScaleBudget JointMixedKept JointMixedNetworkPrice

set_option autoImplicit false
noncomputable section

/-- Even after choosing a particular donor, all fold and walk tests cost
a polynomial after multiplication by n. No reuse is required here. -/
theorem one (l m : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {i j : Fin n}, Ready p q → Hub q j → i ∈ senders j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane),
      ∃ F, JointMixedWalk.Family p q j (kept s τ 8 a) {i} 0 l m F ∧
        n * JointMixedMatch.amount s τ i j 8 a ≤ n*F.card + B*n^(max 56 (3*l+2)) := by
  obtain ⟨B,pay⟩ := JointMixedWalk.price l m
  refine ⟨B,?_⟩
  intro n _ p q z i j r big hi s τ a
  obtain ⟨F,h,cost⟩ := pay r big (Finset.singleton_subset_iff.mpr hi) (kept s τ 8 a) 0
  have d : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,big i⟩
  rw [JointMixedScales.singleton,Finset.card_singleton,zero_mul,zero_add,one_mul,
    ← JointMixedMinority.cardinality r d] at cost
  refine ⟨F,h,(Nat.mul_le_mul_left n cost).trans_eq ?_⟩
  rw [← exponent]
  ring

/-- For the whole star the cost of repeated root removal is at most
k times the original count. The fold and walk tests have the same polynomial
cost as in the single-donor comparison. -/
theorem star (l m : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {j : Fin n}, Ready p q → Hub q j →
      ∀ (s : Sample p q 0 z) (τ : ℝ) (a : Plane) (k : ℕ),
      ∃ F, JointMixedWalk.Family p q j (kept s τ 8 a) (senders j) k l m F ∧
        JointMixedMatch.total s τ j 8 a ≤ F.card + (k*maxCount n + B*n^(max 56 (3*l+2))) := by
  obtain ⟨B,pay⟩ := JointMixedWalk.price l m
  refine ⟨B,?_⟩
  intro n _ p q z j r big s τ a k
  obtain ⟨F,h,cost⟩ := pay r big (Finset.Subset.refl (senders j)) (kept s τ 8 a) k
  rw [population r big]
  refine ⟨F,h,cost.trans (Nat.add_le_add_left
    (Nat.add_le_add (Nat.mul_le_mul_left k (kept_le s τ a)) ?_) _)⟩
  rw [JointMixedStar.count,← exponent]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleComparison
