import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBallot

/-! # The outstanding uniform population estimate

The forward reduction uses just the return-count branch. The
converse loses a power of n and supplies an interface check.
Neither direction supplies the missing uniform bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMidpoint

open Electrostatics Challenge Filter JointMixedNetwork JointMixedNetworkPrice
open JointMixedStar JointOrderStar JointWeakDeleteGeneric JointBatchEnvelope
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K h H A B d W D C E : ℕ}

/-- One prepared family on each sufficiently large full maximizing witness size. -/
def Population (M k R a J K h H A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    JointBatchRemainder.bill p q j T F R h H ≤ A*maxCount (m+1)+B*(m+1)^d

/-- The fixed-parameter residual incidence problem, with no batch-vote alternative. -/
def CampaignMidpoint : Prop := ∃ M k R a J K h H A B d, Population M k R a J K h H A B d

theorem right (test : Population M k R a J K h H A B d) :
    JointBatchExitRows.Target M k R a J K h H A B d := by
  filter_upwards [test] with m ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,paid⟩ := ok
  exact ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,Or.inr paid⟩

theorem statement (test : CampaignMidpoint) :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      (equilibria q p).encard ≤ (C*n^d : ℕ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,test⟩ := test
  exact JointBatchExitRows.statement (right test)

theorem converse (bound : Bound (fun n => C*n^d)) (M k R a J h H : ℕ) :
    ∃ K, Population M k R a J K h H 0 C (d+1) := by
  obtain ⟨K,prep⟩ := JointOrderTarget.available M k R J
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 3] with m high
  intro inst
  obtain ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,_⟩ := prep m (by omega) a
  refine ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,?_⟩
  have le := (kept_le s τ y).trans ((bound_iff_maxCount _).mp bound (m+1) (by omega))
  apply (JointBatchFork.mono _ _ _ _ _ _ _ _ Finset.sdiff_subset).trans
  apply (JointBatchNet.bound r b hf.large.1.sub R h H).trans
  exact (Nat.mul_le_mul_left _ le).trans_eq (by rw [zero_mul,zero_add,pow_succ]; ring)

theorem iff_public : CampaignMidpoint ↔ PolynomialBound := by
  refine ⟨statement,?_⟩
  rintro ⟨C,d,fit⟩
  obtain ⟨K,pay⟩ := converse fit 1 1 1 1 1 1 1
  exact ⟨1,1,1,1,1,K,1,1,0,C,d+1,pay⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMidpoint
