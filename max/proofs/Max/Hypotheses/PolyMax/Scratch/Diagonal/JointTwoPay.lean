import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBill

/-! # Pay the remote two-site class in the two actual reuse sums

The absent signal can occur at any returning user on any axis.
We pay for its root once, then remove both orientations from
the sums. Even repeated traces incur the same single fee.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoPay

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointTwoCore JointTwoCount Finset
open JointSignalFocus (slopeAbs)
open JointSignalSelect (fee)
open JointSignalRank (leading)
open JointSignalGap (Far)
open JointSignalSource (share)
open JointTwoShell
open JointTwoRemote Filter
open JointTwoRate
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 2 ↪ Fin n}

def missing (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  ∃ i ∈ donors T x F, ∃ k, JointBatchReason.test p q j (2*n^17) x i k = .noSignal

def charged (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (D : ℕ) :=
  T.filter fun x => missing p q j T F x ∧ Remote p q j x (bits D n) (n/4)

variable {D : ℕ} (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 A R F)
include r big rich in
theorem sub (budget : FitsBudget n (bits D n) (n/4) (need D (bits D n))) :
    charged p q j T F D ⊆ rootsAt p q T (bits D n) (need D (bits D n)) := by
  intro x hx
  obtain ⟨inT,⟨i,hit,k,status⟩,shape⟩ := mem_filter.mp hx
  have off := (JointOrderSides.quiet r big rich hit).1.1
  have sp := slope_pos ⟨j,r.prepared.active j⟩ off
  exact mem_filter.mpr ⟨inT,Or.inr (JointTwoRemote.pair r big rich hit status shape
    (JointTwoRate.allow sp shape.1 budget))⟩

theorem count :
    ∃ D K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)} {A R : ℕ}, Ready p q → Hub q j →
      Rich p q j T 0 A R F → (charged p q j T F D).card ≤ K*n^4 := by
  obtain ⟨D,C,cap⟩ := JointTwoCount.count
  refine ⟨D,8*C,?_⟩
  filter_upwards [enough D] with n room
  intro _ p q j T F A R ready hub family
  have le := (card_le_card (sub ready hub family room)).trans
    (cap p ⟨j,ready.prepared.active j⟩ T _)
  have hi : bits D n + 1 ≤ 2*n := by
    have h : bits D n ≤ n := Nat.div_le_self ..
    have := NeZero.pos n
    omega
  exact le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 3)).trans_eq (by ring))

theorem pay :
    ∃ D K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)} {A R : ℕ}, Ready p q → Hub q j →
      Rich p q j T 0 A R F → ∀ h H, bill p q j T F R h H ≤
        due p q j T F R h H (kept p q j T F R h H \ charged p q j T F D) + K*n^5 := by
  obtain ⟨D,C,cap⟩ := count
  refine ⟨D,2*C,?_⟩
  filter_upwards [cap] with n price
  intro _ p q j T F A R ready hub family h H
  apply (JointThreeBill.budget ready hub family.family.mixed
    (U := kept p q j T F R h H) sdiff_subset R h H _).trans
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _
    (price ready hub family)).trans_eq (by ring)) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoPay
