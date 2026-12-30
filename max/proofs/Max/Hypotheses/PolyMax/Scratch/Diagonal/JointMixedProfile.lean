import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOverlap
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeries
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLayers

/-! # Two tests on the physical positions reused across legal transfers

At level l the charge counts all positions used by at least l+1
distinct senders into the fixed receiver. The single-threshold test
charges every exceptional position at the full remaining fan size.
The series test allows extensive reuse on a smaller set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedProfile

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open JointMixedStar
open JointMixedOverlap JointMixedWeight JointMixedIntegral RayIntegral RaySurface RayAngle RayAtlas
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space}

def events (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :=
  {y ∈ remaining s τ | l < reuse s τ j y}

def price (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :=
  RayApart.charge p q (events s τ j l)

theorem total (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    bill s τ j = ∑ l ∈ Finset.range (n-1), price s τ j l := by
  obtain ⟨A⟩ := JointMixedOverlap.atlas hp hq s τ
  rw [← JointMixedStar.count j]
  exact JointMixedLayers.sum (T := senders j) (V := fun i => common s τ i j) A
    ((JointMixedOverlap.subset s τ).trans (RayReached.sub s))
    (JointMixedOverlap.measured hp hq s τ) (fun _ _ _ hy => hy.1)
    (fun i _ => joint hp hq s τ i j)

theorem antitone (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) : Antitone (price s τ j) :=
  fun _ _ le => RayApart.mono p q fun _ h => ⟨h.1,le.trans_lt h.2⟩

theorem cap (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) : price s τ j l ≤ maxCount n :=
  (RayApart.mono p q (show events s τ j l ⊆ remaining s τ from fun _ h => h.1)).trans
    (budget hp hq s τ)

theorem threshold (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (k : ℕ) :
    bill s τ j ≤ k * (maxCount n : ℝ≥0∞) + ↑(n-1 : ℕ) * price s τ j k := by
  rw [total hp hq]
  exact JointMixedSeries.threshold _ k (cap hp hq s τ j) (antitone s τ j)

theorem series (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (C : ℝ≥0∞)
    (le : ∀ l < n-1, (l+1:ℝ≥0∞)*(l+2)*price s τ j l ≤ C) : bill s τ j ≤ C := by
  rw [total hp hq]
  exact JointMixedSeries.series _ le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedProfile
