import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBalance

/-! # A polynomial criterion after crediting replacements

One largest receiver for the full sample. The weights and the
opposite-sign debits live on the original roots. For each donor
the credit comes from the actual shortened array of that transfer.
There is no comparison of its positions with the bias terminals.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRelief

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
open JointMixedBalance
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n r A B a : ℕ}

def Test (n r A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
    Floor p q τ ∧ Hub q j ∧ score s τ j r ≤ ↑(returned p q j + A*maxCount n + B*n^a : ℕ)

/-- The outstanding estimate, for one fixed r at least one. -/
def Target (r A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n r A B a

theorem sufficient (h : JointMixedHigh.Target r A B a) : Target r A B a := by
  filter_upwards [h] with n ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,ready,full,floor,hub,cap⟩ := ok
  refine ⟨p,q,z,s,τ,j,ready,full,floor,hub,(smaller s τ j r).trans (cap.trans ?_)⟩
  exact Nat.cast_le.mpr (by omega)

theorem recurrence (hr : 1 ≤ r) (h : Target r A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      (2*(A+r*64)+1)*maxCount n + C*n^(max a 56) := by
  obtain ⟨K,price⟩ := JointPolynomialCrowd.bounds
  refine ⟨2*(B+r*K),?_⟩
  filter_upwards [h,eventually_ge_atTop 128] with n test hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,τ,j,ok,f,g,hub,cap⟩ := test
  apply (increment hr hn ok f s hub g cap).trans
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc 2,add_mul,Nat.mul_assoc r]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_left n (price hn ⟨0,ok.prepared.active 0⟩ s)).trans
  rw [mul_left_comm n,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem polynomial (hr : 1 ≤ r) (h : Target r A B a) : PolynomialMaxwell := by
  obtain ⟨_,inc⟩ := recurrence hr h
  exact JointWeakDeleteGrowth.polynomial inc

theorem forced (no : ¬PolynomialMaxwell) (hr : 1 ≤ r) (A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → ↑(returned p q j+A*maxCount n+B*n^a : ℕ) < score s τ j r := by
  have fail : ¬Target r A B a := fun h => no (polynomial hr h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRelief
