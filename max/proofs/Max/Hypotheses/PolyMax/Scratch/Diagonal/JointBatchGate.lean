import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchClass

/-! # Growth step with explicit dependence on both population losses

H counts omitted labels. D bounds the reciprocal fraction of
retained starts with certificates, up to polynomial error.
Both quantities may vary with the original array size.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGate

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchLimit JointBatchPay JointBatchOdds JointBatchClass Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K H D B : ℕ}

def Witness (n M k R a J K H D B : ℕ) :=
  ∃ m : ℕ, ∃ _ : NeZero m, n = m+1 ∧ JointOrderTarget.Choice m M k R a J K
    fun p q j T F => T.card ≤ D*(rows p q j T F (2*(m+1)^17) H).card+B*(m+1)^55

def Step (n L C : ℕ) :=
  ∃ t : ℕ, 0 < t ∧ 4*t ≤ 3*n ∧ maxCount n ≤ L*(maxCount t+C*n^55)

theorem step (B : ℕ) :
    ∃ C : ℕ, ∀ {n M k R a J K H D : ℕ}, 200000000 ≤ n → 9*H+24 ≤ n → 0 < D →
      Witness n M k R a J K H D B → Step n (2*D*factor H) C := by
  obtain ⟨E,price⟩ := JointBatchPay.price
  obtain ⟨W,charge⟩ := JointPolynomialCrowd.bounds
  refine ⟨216*E+(2*B+20*W),?_⟩
  rintro n M k R a J K H D high large hd
    ⟨m,inst,rfl,p,q,z,s,τ,j,u,r,b,_,g,o,P,F,hf,many⟩
  let T := JointMixedKept.kept s τ 8 u
  let X := rows p q j T F (2*(m+1)^17) H
  have ok : ∀ x ∈ X, JointBatchChoose.Frequent p q j (depth (m+1)) H x :=
    fun _ hx => frequent r b hf.large.1.sub hf.good large hx
  have inc : X ⊆ T := Finset.filter_subset _ _
  obtain ⟨I,Q,lo,hi,off,le⟩ := JointBatchChoose.covers (by omega) inc ok many
  have cap := price r b lo (by omega) off (depth (m+1)) T
  have cut := cap.trans (Nat.add_le_add_left ((JointBatchPay.fee E (Nat.succ_pos m)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m)
      (show 53 ≤ 55 by decide)))) _)
  have low := le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cut) _)
  have small : JointMixedCost.cost s ≤ W*(m+1)^55 :=
    charge (by omega) ⟨0,r.prepared.active 0⟩ s
  have hpos : 0 < 2*D*factor H := by unfold factor; positivity
  refine ⟨I.card,by omega,hi,(JointDoseBlock.retains high s r g o).trans
    ((Nat.add_le_add (Nat.mul_le_mul_left 2 low) (Nat.mul_le_mul_left 20 small)).trans ?_)⟩
  rw [add_mul (216*E),← add_assoc (maxCount I.card),mul_add (2*D*factor H),
    mul_add 2,← mul_assoc 2,← mul_assoc 2 D,add_assoc,← mul_assoc 2 B,← mul_assoc 20 W,← add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hpos) _

def Target (M k R a J K H D B : ℕ) :=
  ∀ᶠ n : ℕ in atTop, Witness n M k R a J K H D B

theorem recurrence (hd : 0 < D) (h : Target M k R a J K H D B) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, JointMixedShrink.Step n (2*D*factor H) C 55 := by
  obtain ⟨C,pay⟩ := step B
  refine ⟨2*D*factor H*C,?_⟩
  filter_upwards [h,eventually_ge_atTop 200000000,eventually_ge_atTop (9*H+24)]
    with n ok large high
  obtain ⟨t,lo,hi,le⟩ := pay large high hd ok
  rw [mul_add,← mul_assoc _ C] at le
  exact ⟨t,lo,hi,le⟩

theorem degree (hd : 0 < D) (h : Target M k R a J K H D B) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(JointMixedFraction.degree (2*D*factor H) 55)) :=
  JointMixedShrink.isolated (recurrence hd h).choose_spec

theorem polynomial (hd : 0 < D) (h : Target M k R a J K H D B) : PolynomialMaxwell :=
  JointMixedShrink.polynomial (recurrence hd h).choose_spec

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGate
