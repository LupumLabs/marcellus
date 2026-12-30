import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchQuasi
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSubexp

/-! # An explicit degree-55 test and weaker rates on the same rows

For example four missing labels and even one certified start per
4096 retained starts suffice. Both counts allow the proved
additive error.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchExit

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchGate JointBatchOdds Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K H D B A P U C L d : ℕ}

theorem fits {t : ℕ} (small : 4*t ≤ 3*n) (budget : 2*L*3^55 ≤ 4^55) :
    2*L*t^55 ≤ n^55 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^55 by decide)
  calc
    _ = 2*L*(4*t)^55 := by rw [mul_pow]; ring
    _ ≤ 2*L*(3*n)^55 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = 2*L*3^55*n^55 := by rw [mul_pow,← mul_assoc (2*L)]
    _ ≤ _ := Nat.mul_le_mul_right _ budget

theorem degree55 (hd : 0 < D) (h : JointBatchGate.Target M k R a J K H D B)
    (budget : 2*(2*D*factor H)*3^55 ≤ 4^55) :
    ∃ c : ℕ, IsolatedBound (fun n => c*n^55) := by
  obtain ⟨C,pay⟩ := recurrence hd h
  apply JointMixedFraction.isolated (B := C) (a := 55) le_rfl
  filter_upwards [pay] with n step
  obtain ⟨t,ht,small,cap⟩ := step
  exact ⟨t,_,ht,by omega,fits small budget,cap⟩

theorem four (h : JointBatchGate.Target M k R a J K 4 4096 B) :
    ∃ c : ℕ, IsolatedBound (fun n => c*n^55) :=
  degree55 (by decide) h (by decide)

theorem weak (h : JointBatchQuasi.Target M k R a J K B A U P) :
    SignSpread.Rate.Subexp := by
  apply JointBatchSubexp.subexp (M := M) (k := k) (R := R) (a := a) (J := J) (K := K) (B := B)
  intro d hd
  filter_upwards [h,SignSpread.Rate.poly U d P hd,SignSpread.Rate.poly (2^A) d A hd,
    eventually_gt_atTop 0] with n ok loss poly pos
  obtain ⟨H,D,low,hd',price,wit⟩ := ok
  have le := (JointBatchQuasi.multiplier pos low).trans poly
  exact ⟨H,D,(pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp le,hd',
    price.trans loss,wit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchExit
