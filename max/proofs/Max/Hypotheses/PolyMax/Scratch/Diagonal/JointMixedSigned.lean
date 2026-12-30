import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedUnion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBalance

/-! # An exact integral for the signed transfer cost

At an ordinary bias terminal the two possible starts have opposite
determinant signs. For a fixed sender only one can be charged, even
if both stop on that transfer. The equality counts distinct physical
positions and distinct sending sites, with no factor of two.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSigned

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
open JointMixedUnion RayCount
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {i j : Fin n} {τ : ℝ} {r : ℕ}

def eligible (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) (r : ℕ) :=
  Finset.univ.filter fun a =>
    (r:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ (z a)) < 1 ∧
      stopsAt p q i j (z a) ∧ against p q i (z a)

def positions (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) (r : ℕ) :=
  collected s (remaining s τ) (eligible s τ i j r)

def multiplicity (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :=
  JointMixedWeight.overlap (senders j) (fun i => positions s τ i j r)

theorem once (s : Sample p q 0 z) {y : Space} (hy : y ∈ ends s)
    (good : Good p q (dir (bearing p q y))) {a b : Fin m}
    (aa : arrives s a y) (ab : arrives s b y) (ha : a ∈ eligible s τ i j r)
    (hb : b ∈ eligible s τ i j r) : a = b :=
  JointMixedParity.unique (σ := JointWeakDeleteIdentity.opposite (q i)) s hy good aa ab
    (Finset.mem_filter.mp ha).2.2.2 (Finset.mem_filter.mp hb).2.2.2

theorem sum (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :
    score s τ j r = ∑ i ∈ senders j, RayApart.charge p q (positions s τ i j r) := by
  have eq (i : Fin n) : RayApart.charge p q (positions s τ i j r) =
      ∑ a ∈ eligible s τ i j r, JointMixedRoot.weight s τ (z a) :=
    exact_charge hp hq s (JointMixedOverlap.subset s τ) (JointMixedOverlap.measured hp hq s τ)
      (σ := JointWeakDeleteIdentity.opposite (q i))
      (T := eligible s τ i j r) (fun _ ha => (Finset.mem_filter.mp ha).2.2.2)
  simp_rw [eq]
  rw [score,strong,Finset.sum_filter,rows,Finset.sum_image s.inj.injOn]
  simp only [eligible,Finset.sum_filter]
  rw [Finset.sum_comm (s := senders j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with high
  · simp only [high,true_and]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [debit,send,Finset.filter_filter]
  simp [high]

theorem integral (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :
    score s τ j r = JointMixedIntegral.value p q (remaining s τ)
      (fun y => multiplicity s τ j r y) := by
  obtain ⟨A⟩ := JointMixedOverlap.atlas hp hq s τ
  rw [sum hp hq]
  exact (JointMixedIntegral.identity (T := senders j) (V := fun i => positions s τ i j r)
    A ((JointMixedOverlap.subset s τ).trans (RayReached.sub s)) (fun _ _ _ h => h.1)
    (fun _ _ => JointMixedUnion.measured s (JointMixedOverlap.measured hp hq s τ) _)).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSigned
