import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEither

/-! # Use distinct successful voters or pay the post-screen bill

The quantity v counts vetoed labels, u bounds reciprocal coverage.
The first test need not use either of the two named anchor classes.
On the second branch there is no visibility requirement.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBallot

open Electrostatics Challenge Filter JointMixedNetwork JointMixedNetworkPrice
open JointMixedStar JointOrderStar JointWeakDeleteGeneric JointBatchOdds
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {v u w : ℕ → ℕ} {n m M k R a J K h H A B d W D C E : ℕ}

def Target (M k R a J K h H A B d : ℕ) (v u : ℕ → ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    (∃ X ⊆ T, (∀ x ∈ X, JointBatchChoose.Frequent p q j (JointBatchPay.depth (m+1))
       (v (m+1)) x) ∧ T.card ≤ u (m+1)*X.card + B*(m+1)^55) ∨
    JointBatchRemainder.bill p q j T F R h H ≤ A*maxCount (m+1)+B*(m+1)^d

theorem convert (win : Target M k R a J K h H A B d v u)
    (size : ∀ᶠ n : ℕ in atTop, 0 < u n ∧ 2*u n*factor (v n) ≤ w n) :
    JointBatchEither.Target M k R a J K h H A B d w := by
  obtain ⟨N,ok⟩ := eventually_atTop.mp size
  filter_upwards [win,eventually_ge_atTop (N+8)] with m pick high
  intro inst
  obtain ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,alt⟩ := pick
  refine ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,?_⟩
  refine alt.imp_left ?_
  rintro ⟨X,sub,vote,many⟩
  obtain ⟨hd,fit⟩ := ok (m+1) (by omega)
  rw [mul_assoc] at fit
  have hf' : 0 < factor (v (m+1)) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact ⟨_,Nat.mul_pos hd hf',fit,JointBatchChoose.covers (by omega) sub vote many⟩

theorem four (win : Target M k R a J K h H A B d (fun _ => 4) (fun _ => 4096)) :
    JointBatchEither.Target M k R a J K h H A B d (fun _ => 2^23) :=
  convert win (Eventually.of_forall fun _ => by decide)

theorem subexp (win : Target M k R a J K h H A B d v u)
    (pos : ∀ᶠ n : ℕ in atTop, 0 < u n)
    (small : ∀ s : ℕ, 0 < s → ∀ᶠ n : ℕ in atTop, v n ≤ n/s ∧ u n ≤ 2^(n/s)) :
    SignSpread.Rate.Subexp := by
  refine JointBatchEither.subexp fun s hs => convert win ?_
  filter_upwards [pos,small (16*s) (by omega),eventually_ge_atTop (64*s)] with n hn low high
  exact ⟨hn,(JointBatchSubexp.room hs high low.1 low.2).2⟩

theorem anchor (win : JointBatchExitRows.Target M k R a J K h H A B d) :
    Target M k R a J K h H A B d (fun _ => 4) (fun _ => 4096) := by
  filter_upwards [win,eventually_ge_atTop 60] with m ok high
  intro inst
  obtain ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,alt⟩ := ok
  refine ⟨p,q,z,s,τ,j,y,r,b,f,g,o,P,F,hf,alt.imp_left fun many => ?_⟩
  exact ⟨_,Finset.filter_subset _ _,fun _ hx =>
    JointBatchClass.frequent r b hf.large.1.sub hf.good (by omega) hx,many⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBallot
