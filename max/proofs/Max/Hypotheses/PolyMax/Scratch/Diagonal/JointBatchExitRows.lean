import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVerdict

/-! # A per-size public endpoint after the quartet extraction

The batch vote and the two remaining charges use the same
prepared witness. Repetition preserves unpaid status, fixed
donor identities and actual mates, with no tangent assertion.
The population alternative itself remains open.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchExitRows

open Electrostatics Challenge Filter JointMixedNetwork JointDoseNet JointBatchNet
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {M k R a J K h H A B d c D e n : ℕ}

def Target (M k R a J K h H A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    T.card ≤ 4096*(JointBatchClass.rows p q j T F (2*(m+1)^17) 4).card + B*(m+1)^55 ∨
      JointBatchRemainder.bill p q j T F R h H ≤ A*maxCount (m+1)+B*(m+1)^d

theorem improve (old : JointBatchFork.Four M k R a J K h H A B d) :
    Target M k R a J K h H A B d := by
  filter_upwards [old] with m ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win⟩ := ok
  exact ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win.imp_right
    (fun low => (JointBatchFork.mono _ _ _ _ _ _ _ _ Finset.sdiff_subset).trans low)⟩

theorem reduce (goal : Target M k R a J K h H A B d) :
    ∃ C, JointBatchFork.Four M k R a J K h H A C (max d 60) := by
  obtain ⟨C,charge⟩ := JointBatchRemainder.pay R
  refine ⟨B+C,?_⟩
  filter_upwards [goal,eventually_ge_atTop 6] with m ok large
  intro inst
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  rcases win with many|low
  · left
    exact many.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
  right
  apply (charge r b hf.large.1.sub hf.good (by omega) h H).trans
  apply (Nat.add_le_add_right low _).trans
  rw [add_assoc,add_mul]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left ..)))
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right ..)))) _

theorem degree (goal : Target M k R a J K h H A B d) :
    ∃ C : ℕ, IsolatedBound (fun n =>
      C*n^(max (max d (56+a)) (A+12*H+4*h+106))) := by
  have fit := JointBatchFork.degree (JointBatchFork.four (reduce goal).choose_spec)
  rwa [show max (max (max (max d 60) (3+57+0)) (56+a)) (A+12*H+4*h+106) =
    max (max d (56+a)) (A+12*H+4*h+106) by omega] at fit

theorem statement (goal : Target M k R a J K h H A B d) :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      (equilibria q p).encard ≤ (C*n^d : ℕ) := by
  obtain ⟨C,fit⟩ := degree goal
  exact Challenge.polynomial_iff.mpr ⟨C,_,fit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchExitRows
