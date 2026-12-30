import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReceipt

/-! # Linear-depth angular loss on the pre-sparse sample

For n labels let B = ⌊log₂ n⌋. The window width is 2/2^B,
strictly less than 4/n. A fixed receiver then incurs at least
M(M−9) early losses weighted by the actual arrival charge, where
M=n−2 is the size of the retained sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBudget

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open JointWeakUse JointWeakDebit RaySurface MeasureTheory
open BranchPairsRaySendReceipt JointPolynomialCrowd JointPolynomialPrice

set_option autoImplicit false
noncomputable section


variable {n m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {τ η : ℝ}

def debit (n : ℕ) := bits n - 4

theorem height (hn : 128 ≤ n) : (2:ℝ)^bits n * width (debit n) = 2 := by
  have four : 4 ≤ bits n := (show 4 ≤ 7 by decide).trans (room hn).1
  have e : bits n = debit n + 3 + 1 := by unfold debit; omega
  conv_lhs => lhs; rw [e,pow_succ,mul_comm]
  rw [width,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem cost (hn : 128 ≤ n) : n * width (debit n) < 4 := by
  letI : NeZero n := ⟨by omega⟩
  have bound : (n:ℝ) < 2 * 2^bits n := by
    exact_mod_cast (show n < 2 * 2^bits n from (JointPolynomialPrice.range n).2)
  have e := mul_lt_mul_of_pos_right bound (BranchPairsRayWeakReplay.size (debit n)).1
  rwa [mul_assoc,height hn,show (2:ℝ)*2=4 by norm_num] at e

theorem lower (hn : 128 ≤ N m) :
    (((2*m-9 : ℕ) : ℝ≥0∞) * (2*m : ℕ)) ≤
      ((2*m-5 : ℕ) : ℝ≥0∞) * (2*m : ℕ) * ENNReal.ofReal (1-width (debit (N m))) := by
  have enough : 9 ≤ 2*m := by unfold N at hn; omega
  have step : (((2*m-9 : ℕ) : ℝ)) ≤ ((2*m-5 : ℕ) : ℝ) * (1-width (debit (N m))) := by
    have fee := cost hn
    have pos := (BranchPairsRayWeakReplay.size (debit (N m))).1
    have up : (↑(2*m-5:ℕ):ℝ) * width (debit (N m)) < 4 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show 2*m-5 ≤ N m by unfold N; omega))
        pos.le).trans_lt fee
    rw [Nat.cast_sub enough,Nat.cast_sub (show 5 ≤ 2*m by omega)]
    rw [Nat.cast_sub (show 5 ≤ 2*m by omega)] at up
    push_cast at up ⊢
    linarith
  have amount := ENNReal.ofReal_le_ofReal step
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at amount
  rw [mul_right_comm _ (↑(2*m:ℕ) : ℝ≥0∞)]
  exact mul_le_mul_left amount _

theorem price (hn : 128 ≤ N m) (v : Sample a.1 a.2 0 z)
    (paid : Bill v τ (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) η)
    (j : Fin (N m)) :
    ((2*m-9 : ℕ) : ℝ≥0∞) * (2*m : ℕ) ≤
      product v τ (linear (N m)) (bits (N m)) (bits (N m)) j η :=
  (lower hn).trans (paid.paid j)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBudget
