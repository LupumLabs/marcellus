import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendOppose

/-! # The weighted loss still grows quadratically with the sign constraint

Only stopped senders whose original charge opposes the original
determinant are counted. The angular weight is measured on the same
root immediately before the sparse cutoff. Counting needs no
prediction of the determinant at any other point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCredit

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
open BranchPairsRaySendBudget
open BranchPairsRaySendOppose BranchPairsRaySendLinear

set_option autoImplicit false
noncomputable section


variable {n k m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {u : Fin k → Space}
  {x : Space} {a : Data (N m)} {z : Fin (2*m) → Space} {s ε η R h δ τ : ℝ}

def opposite (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (η : ℝ) :=
  (stops p q j x η).filter fun i => against p q i x

def signed [NeZero n] (v : Sample p q 0 u) (τ : ℝ) (j : Fin n) (η : ℝ) :=
  ∑ x ∈ rows v, ((opposite p q j x η).card : ℝ≥0∞) *
    BranchPairsRaySendTrace.weight v τ (linear n) (bits n) (bits n) x

theorem one (reg : Generic a) (root : Nondegenerate a.1 a.2 x) (j : Fin (N m))
    (all : donors j ⊆ stops a.1 a.2 j x η) : m-2 ≤ (opposite a.1 a.2 j x η).card :=
  (BranchPairsRaySendOppose.minimum reg root j).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ all))

theorem lower (hn : 128 ≤ N m) :
    ((2*m-9 : ℕ) : ℝ≥0∞) ≤
      ((2*m-5 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1-width (debit (N m))) := by
  let M : ℝ≥0∞ := ↑(2*m:ℕ)
  have hM : 0 < 2*m := by unfold N at hn; omega
  have nz : M ≠ 0 := by unfold M; positivity
  have top : M ≠ ⊤ := ENNReal.natCast_ne_top _
  have bound := BranchPairsRaySendBudget.lower hn
  rw [mul_right_comm _ (↑(2*m:ℕ) : ℝ≥0∞)] at bound
  exact (ENNReal.mul_le_mul_iff_left nz top).mp bound

theorem pay (hn : 128 ≤ N m)
    (b : Basin a z (bill (N m) s (linear (N m))) R h δ)
    (r : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b)
    (floor : Floor a.1 a.2 τ) (j : Fin (N m)) :
    ((2*m-9 : ℕ) : ℝ≥0∞) * (↑(m-2 : ℕ) : ℝ≥0∞) ≤ signed b.sample τ j η := by
  obtain ⟨T,sub,many,fall⟩ := r.common
  let g := ENNReal.ofReal (1-width (debit (N m)))
  have part (x) (hx : x ∈ T) : (↑(m-2:ℕ):ℝ≥0∞) * g ≤
      ((opposite a.1 a.2 j x η).card : ℝ≥0∞) *
      BranchPairsRaySendTrace.weight b.sample τ (linear (N m)) (bits (N m)) (bits (N m)) x :=
    mul_le_mul' (Nat.cast_le.mpr (one r.regular (regular b.sample x (sub hx)) j (fall x hx j)))
      ((r.all τ floor).weight x (sub hx))
  have charge := Finset.sum_le_sum part
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_right_comm] at charge
  have major := (lower hn).trans (mul_le_mul_left (Nat.cast_le.mpr many) g)
  exact (mul_le_mul_left major _).trans
    (charge.trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => bot_le))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCredit
