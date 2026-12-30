import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPacking
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKept

/-! # Disjoint opposite pairs on the same bearing across all donors

Both endpoints are retained original roots with ordinary unpaid
observations. Each pair lives on a single transfer, although the
first stops can occur at different times. The discarded costs are
paid only through the common complement of the retained sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMatch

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
open JointMixedKept JointMixedPacking JointWeakDeletePolynomialContact
open JointWeakDeleteContact JointWeakDeletePairs JointMixedReplacement
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space} {τ : ℝ} {a : Plane} {i j : Fin n}

def amount (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) (r : ℕ) (a : Plane) :=
  JointMixedPacking.count p q i j (kept s τ r a)

def total (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) (a : Plane) :=
  ∑ i ∈ senders j, amount s τ i j r a

omit [NeZero n] in
theorem old (ok : Ready p q) (full : DeleteStart.Full p q)
    (s : Sample p q 0 z) (d : Directed q i j) :
    Nonempty (Bundle p q i j (rows s) (capacity p q i j)) := by
  obtain ⟨f,g,fi,gi,links⟩ := packing ok d
  refine ⟨⟨f,g,fi,gi,links,fun b => ?_⟩⟩
  rw [inventory ok full s]
  exact ⟨(JointWeakDeletePartition.member ok.prepared.initial).mpr (links b).1,
    (JointWeakDeletePartition.member ok.prepared.initial).mpr (links b).2.1⟩

theorem one (hn : 2 ≤ n) (ok : Ready p q) (full : DeleteStart.Full p q)
    (s : Sample p q 0 z) (d : Directed q i j) (τ : ℝ) (r : ℕ) (a : Plane) :
    change n ≤ 2 * amount s τ i j r a + 2 * (dropped s τ r a).card + 1 := by
  obtain ⟨b⟩ := old ok full s d
  have part : capacity p q i j ≤ amount s τ i j r a + (dropped s τ r a).card :=
    JointMixedPacking.restrict b _
  have price := JointMixedPair.price hn ok full d
  omega

theorem sum (hn : 2 ≤ n) (ok : Ready p q) (full : DeleteStart.Full p q)
    (s : Sample p q 0 z) (big : Hub q j) (τ : ℝ) (r : ℕ) (a : Plane) :
    (n-1) * change n ≤
      2 * total s τ j r a + (n-1) * (2 * (dropped s τ r a).card + 1) := by
  have each (i) (hi : i ∈ senders j) : change n ≤
      2 * amount s τ i j r a + (2 * (dropped s τ r a).card + 1) := by
    rw [← add_assoc]
    exact one hn ok full s ⟨(Finset.mem_erase.mp hi).1,big i⟩ τ r a
  have all := Finset.sum_le_sum each
  rwa [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,JointMixedStar.count,← Finset.mul_sum] at all

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMatch
