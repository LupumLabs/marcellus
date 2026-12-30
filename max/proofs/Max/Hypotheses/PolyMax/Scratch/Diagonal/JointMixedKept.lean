import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWindow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedParity

/-! # Common regular observations of the original high-weight roots

Discard the low-weight roots and the roots missing a single ordinary
bearing. The price below charges each discarded root n times, before
looking at any donor or any pairing. Each retained root has an actual
unpaid terminal on that bearing. Distinct starts of one sign give
distinct physical positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKept

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open JointWeakDeleteTips JointWeakDeleteInventory
open JointMixedBearings
open JointMixedMiss
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {τ : ℝ} {a : Plane} {x : Space}

def kept (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) (a : Plane) :=
  (strong s τ r).filter fun x => a ∈ seen s τ x

def dropped (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) (a : Plane) :=
  rows s \ kept s τ r a

def Cheap (s : Sample p q 0 z) (τ : ℝ) (a : Plane) :=
  a ∈ RayBudget.square ∧ Good p q (dir a) ∧ ((miss s τ a).card : ℝ≥0∞) ≤ deficit s τ

theorem exists_cheap (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : ∃ a, Cheap s τ a :=
  JointMixedWindow.square hp hq s τ

theorem member (s : Sample p q 0 z) (hx : x ∈ kept s τ r a) :
    x ∈ rows s ∧ (r:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ x) < 1 ∧
      ∃ y ∈ trace p q (remaining s τ) x, bearing p q y = a := by
  obtain ⟨mem,_,obs⟩ := Finset.mem_filter.mp hx
  exact ⟨(Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2,obs⟩

theorem lost (s : Sample p q 0 z) (obs : Cheap s τ a) (r : ℕ) :
    ((dropped s τ r a).card : ℝ≥0∞) ≤ ↑(r+1 : ℕ) * deficit s τ := by
  have sub : dropped s τ r a ⊆ low s τ r ∪ miss s τ a := by
    intro x hx
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hx
    by_cases high : x ∈ strong s τ r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨mem,obs.1,fun yes => no (Finset.mem_filter.mpr ⟨high,yes⟩)⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem,high⟩)
  apply (Nat.cast_le.mpr ((Finset.card_le_card sub).trans (Finset.card_union_le ..))).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (discarded s τ r) obs.2.2

theorem priced (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (obs : Cheap s τ a) (r : ℕ) :
    n * (dropped s τ r a).card ≤ (r+1) * (64*m + n*JointMixedCost.cost s) := by
  have sum := mul_le_mul_right (lost s obs r) (n:ℝ≥0∞)
  rw [mul_left_comm] at sum
  exact_mod_cast sum.trans (mul_le_mul_right (JointMixedDiscount.scaled hn hp hq h s) _)

theorem injective (s : Sample p q 0 z) (obs : Cheap s τ a) {σ : Bool}
    {u v : Fin m} {y : Space} (hu : y ∈ trace p q (remaining s τ) (z u))
    (hv : y ∈ trace p q (remaining s τ) (z v)) (eq : bearing p q y = a)
    (su : RayCount.side σ (LevelBalance.volume p q z u))
    (sv : RayCount.side σ (LevelBalance.volume p q z v)) : u = v :=
  JointMixedParity.unique s (JointMixedOverlap.subset s τ hu.1)
    (eq.symm ▸ obs.2.1) hu.2 hv.2 su sv

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKept
