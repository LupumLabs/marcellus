import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPay
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBlock
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShrink

/-! # One batch test at the original full maximizing witness

The retained starts, common receiver, admissible family and all
comparison precision parameters are fixed before choosing the
terminal vector. No shortening windows enter this reduction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTarget

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchLimit JointBatchPay JointMixedShrink Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K D B : ℕ}

def Covers [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (D B : ℕ) :=
  ∃ (I : Finset (Fin n)) (Q : Fin n → ℝ), 4 ≤ I.card ∧ 4*I.card ≤ 3*n ∧
    (∀ i ∉ I, Q i = 0) ∧ T.card ≤ D*(hits p q Q j (depth n) T).card + B*n^55

def Target (M k R a J K D B : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K
    fun p q j T _ => Covers p q j T D B

theorem recurrence (h : Target M k R a J K D B) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Step n (2*D) C 55 := by
  obtain ⟨E,bound⟩ := JointBatchPay.price
  obtain ⟨W,cost⟩ := JointPolynomialCrowd.bounds
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨2*(D*(216*E)+B)+20*W,?_⟩
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000] with n hn high
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,τ,j,u,r,b,_,g,o,_,_,_,I,Q,lo,hi,off,cover⟩ := large m (by omega)
    have cap := bound r b lo (by omega) off (depth (m+1)) (JointMixedKept.kept s τ 8 u)
    have cut := cap.trans (Nat.add_le_add_left ((fee E (Nat.succ_pos m)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m)
        (show 53 ≤ 55 by decide)))) _)
    have low := cover.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cut) _)
    have small : JointMixedCost.cost s ≤ W*(m+1)^55 :=
      cost (by omega) ⟨0,r.prepared.active 0⟩ s
    exact ⟨I.card,by omega,hi,(JointDoseBlock.retains high s r g o).trans
      ((Nat.add_le_add (Nat.mul_le_mul_left 2 low) (Nat.mul_le_mul_left 20 small)).trans_eq
        (by simp only [add_mul,mul_add,mul_assoc,add_assoc]))⟩

theorem degree (h : Target M k R a J K D B) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(JointMixedFraction.degree (2*D) 55)) :=
  JointMixedShrink.isolated (recurrence h).choose_spec

theorem polynomial (h : Target M k R a J K D B) : PolynomialMaxwell :=
  JointMixedShrink.polynomial (recurrence h).choose_spec

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTarget
