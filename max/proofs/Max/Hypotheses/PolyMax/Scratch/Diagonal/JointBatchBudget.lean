import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEnvelope
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFixed

/-! # Turn the residual bill or a single terminal inventory into a local step

Use the original round fee once. The leading-label tests and
short-row payment have been deducted before the residual bill.
The terminal vector can come from any collection of trials.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBudget

open Electrostatics Challenge Filter JointMixedNetwork JointMixedNetworkPrice
open JointMixedStar JointOrderStar JointWeakDeleteGeneric JointBatchEnvelope
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K h H A B d W D C E : ℕ}

def Win (m M k R a J K h H A B d W : ℕ) [NeZero m] :=
  JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    (∃ D, 0 < D ∧ 2*D ≤ W ∧ JointBatchTarget.Covers p q j T D B) ∨
    JointBatchRemainder.bill p q j T F R h H ≤ A*maxCount (m+1)+B*(m+1)^d

theorem star [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}
    (r : Ready p q) (b : Hub q j) (size : T.card ≤ maxCount n)
    (large : JointCycleStarTarget.Large p q j T M k R a K F)
    (good : Good p q j T (2*n^17) F)
    (paid : JointDoseNet.net p q j T F R h H ≤ A*maxCount n + B*n^d + C*n^60) :
    2*(pool p q j T).card ≤ (A+12*H+4*h+6)*maxCount n +
      (B+C+2*K)*n^(max (max d (56+a)) 60) := by
  have dev := JointDoseNet.price r b large.1.sub good R h H
  have bill := JointDosePaid.budget r b large.1.rich good h
  have cmp := (JointOrderReuse.compare r b large.1.sub).2
  have cost := JointSliceExcess.small r b large.1.sub
  have total := large.2
  have up (u i : ℕ) (le : i ≤ max (max d (56+a)) 60) :=
    Nat.mul_le_mul_left u (Nat.pow_le_pow_right (NeZero.pos n) le)
  have ud := up B d (by omega)
  have uc := up C 60 (by omega)
  have uk := up K (56+a) (by omega)
  have ul := Nat.mul_le_mul_left (12*H) size
  have um := Nat.mul_le_mul_left (4*h) size
  rw [add_mul,add_mul,add_mul,add_mul,add_mul, mul_assoc 2 K]
  omega

theorem step (R B K : ℕ) :
    ∃ C E : ℕ, ∀ {m M k a J h H A d W : ℕ} [NeZero m],
      200000000 ≤ m+1 → 1000*(A+12*H+4*h+6)+1 ≤ m+1 →
      Win m M k R a J K h H A B d W →
      (∃ L ≤ W, JointBatchGate.Step (m+1) L C) ∨
      Increment (m+1) (A+12*H+4*h+6) E (max (max d (56+a)) 60) := by
  obtain ⟨U,price⟩ := JointBatchPay.price
  obtain ⟨V,charge⟩ := JointPolynomialCrowd.bounds
  obtain ⟨Y,paid⟩ := JointBatchRemainder.pay R
  refine ⟨216*U+(2*B+20*V),2000*(B+Y+2*K)+20000*V+1000,?_⟩
  rintro m M k a J h H A d W inst high large ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win⟩
  let T := JointMixedKept.kept s τ 8 u
  have small : JointMixedCost.cost s ≤ V*(m+1)^55 :=
    charge (by omega) ⟨0,r.prepared.active 0⟩ s
  rcases win with ⟨D,hd,fit,I,Q,lo,hi,off,le⟩|due
  · have cap := price r b lo (by omega) off (JointBatchPay.depth (m+1)) T
    have cut := cap.trans (Nat.add_le_add_left ((JointBatchPay.fee U (Nat.succ_pos m)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m)
        (show 53 ≤ 55 by decide)))) _)
    have low := le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cut) _)
    refine Or.inl ⟨2*D,fit,I.card,by omega,hi,(JointDoseBlock.retains high s r g o).trans
      ((Nat.add_le_add (Nat.mul_le_mul_left 2 low) (Nat.mul_le_mul_left 20 small)).trans ?_)⟩
    rw [add_mul (216*U),← add_assoc (maxCount I.card),mul_add (2*D),
      mul_add 2,← mul_assoc 2,add_assoc,← mul_assoc 2 B,← mul_assoc 20 V,← add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*D)) _
  right
  have net := (paid r b hf.large.1.sub hf.good (by omega) h H).trans
    (Nat.add_le_add_right due _)
  have pay := star r b (kept_le s τ u) hf.large hf.good net
  rw [← population r b] at pay
  obtain ⟨i,hi,le⟩ := JointMixedAverage.choose (by omega) s pay
  have dir : JointWeakDeleteTips.Directed q i j := ⟨(Finset.mem_erase.mp hi).1,b i⟩
  have res := JointMixedRate.advance high s r f g dir o small
    (JointMixedAverage.scaled (by omega) large (JointPolynomialPrice.range (m+1)).1 le)
  rwa [max_eq_left (by omega : 56 ≤ max (max d (56+a)) 60)] at res

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBudget
