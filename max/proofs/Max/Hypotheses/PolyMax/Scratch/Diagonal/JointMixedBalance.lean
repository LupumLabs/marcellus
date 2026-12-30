import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReplacement

/-! # Only nearly full-weight stops opposite to the donor must be charged

All lower weights can be debited at the full sender count. For the
remaining roots the same angular deficit also pays for the difference
between the weighted and unweighted costs. Each replacement is
credited at one full unit, with no angular condition at the endpoint.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBalance

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open JointWeakDeleteTips JointWeakDeleteInventory
open JointWeakDeletePairs JointWeakDeleteIdentity JointWeakDeleteSigned JointWeakDeleteIndex
open JointWeakDeleteFamily JointWeakDeleteMerge JointWeakDeleteRegion
open JointMixedReplacement
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {x : Space} {j : Fin n}

def score (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :=
  ∑ x ∈ strong s τ r, (debit p q j x : ℝ≥0∞) * JointMixedRoot.weight s τ x

theorem smaller (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :
    score s τ j r ≤ effort s τ j r :=
  Finset.sum_le_sum fun x _ => mul_le_mul_left (Nat.cast_le.mpr (limited p q j x)) _

theorem paid (hr : 1 ≤ r) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    (↑(∑ x ∈ rows s, debit p q j x) : ℝ≥0∞) ≤
      score s τ j r + r * (n * deficit s τ) := by
  rw [score,strong,Finset.sum_filter,Nat.cast_sum,deficit,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have le : (debit p q j x : ℝ≥0∞) ≤ n := Nat.cast_le.mpr
    ((limited p q j x).trans ((size p q j x).trans (Nat.sub_le ..)))
  split_ifs with high
  · have large : (1:ℝ≥0∞) ≤ r := by exact_mod_cast hr
    apply le_trans _ (add_le_add le_rfl
      ((mul_le_mul_left le _).trans (le_mul_of_one_le_left' large)))
    rw [← mul_add,add_tsub_cancel_of_le (JointMixedRoot.one hp hq s τ hx),mul_one]
  rw [zero_add,mul_left_comm]
  exact le.trans (le_mul_of_one_le_right' (le_of_not_gt high))

variable {A B a : ℕ} {w : Fin (maxCount n) → Space}

theorem increment (hr : 1 ≤ r) (hn : 128 ≤ n) (ok : Ready p q) (full : DeleteStart.Full p q)
    (s : Sample p q 0 w) (hub : Hub q j) (h : Floor p q τ)
    (cap : score s τ j r ≤ ↑(returned p q j + A*maxCount n + B*n^a : ℕ)) :
    n * change n ≤ (2*(A+r*64)+1)*maxCount n + 2*(B*n^a + r*(n*JointMixedCost.cost s)) := by
  have hp := ok.prepared.inj
  have hq := ok.prepared.active
  have sum := (paid hr hp hq s τ j).trans
    (add_le_add cap (mul_le_mul_right (JointMixedDiscount.scaled hn hp hq h s) _))
  have bound : (∑ x ∈ rows s, debit p q j x) ≤
      returned p q j + A*maxCount n + B*n^a + r*(64*maxCount n + n*JointMixedCost.cost s) :=
    by exact_mod_cast sum
  have count := (JointMixedReplacement.actual (by omega) ok full s hub).trans
    (Nat.mul_le_mul_left 2 bound)
  rw [mul_add (n-1),mul_one] at count
  calc
    _ = (n-1)*change n + change n := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
    _ ≤ 2*(A*maxCount n+B*n^a + r*(64*maxCount n + n*JointMixedCost.cost s)) + maxCount n :=
      Nat.add_le_add (by omega) (Nat.sub_le ..)
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBalance
