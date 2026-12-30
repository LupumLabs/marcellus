import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedFull
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCost

/-! # The angular discount on the original roots is limited

At the fixed linear depth D the sum of all shortfalls 1−w is at
most 32m/D plus the degree-55 fee. Count a removed position once
per arriving label and invoke the two-arrival bound almost everywhere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeficit

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def deficit (s : Sample p q 0 z) (τ : ℝ) :=
  ∑ x ∈ rows s, (1 - JointMixedRoot.weight s τ x)

theorem complement (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) :
    deficit s τ + named s (remaining s τ) Finset.univ = m := by
  rw [deficit,rows,Finset.sum_image s.inj.injOn,named,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin m, (1:ℝ≥0∞) := Finset.sum_congr rfl fun i _ =>
      tsub_add_cancel_of_le
        (JointMixedRoot.one hp hq s τ (Finset.mem_image_of_mem z (Finset.mem_univ i)))
    _ = _ := by simp

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) :
    named s (ends s) Finset.univ = named s (removed s τ) Finset.univ +
      named s (remaining s τ) Finset.univ := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  have ms := RayReached.measurable hp hq s
  have mt := JointMixedOverlap.measured hp hq s τ
  unfold named
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let X := trace p q (ends s) (z i)
  let Y := trace p q (remaining s τ) (z i)
  have sub : X ⊆ ends s := fun _ h => h.1
  let B := trim A sub (JointMixedAccount.measured s ms i)
  have dom := sub.trans (RayReached.sub s)
  have inc : Y ⊆ X := fun _ h => ⟨JointMixedOverlap.subset s τ h.1,h.2⟩
  have eq : X \ Y = trace p q (removed s τ) (z i) := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1,fun hy => h.2 ⟨hy,h.1.2⟩⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,fun hy => h.1.2 hy.1⟩⟩
  rw [RayApart.charge,angular B dom RayBudget.measurable,
    RayApart.split B dom inc (JointMixedAccount.measured s mt i),eq]

theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) :
    deficit s τ ≤ n + 2 * RayApart.charge p q (removed s τ) := by
  have full := JointMixedFull.charge hp hq s
  have eq := complement hp hq s τ
  have small : named s (remaining s τ) Finset.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_add_self.trans_eq eq)
  apply ENNReal.le_of_add_le_add_right small
  rw [eq]
  rw [split hp hq s τ,← add_assoc] at full
  exact full.trans (add_le_add (add_le_add le_rfl
    (JointMixedAccount.upper hp hq s (JointMixedCost.measured hp hq s τ)
      sdiff_subset (JointMixedCost.measured hp hq s τ) (fun _ _ _ h => h.1))) le_rfl)

theorem priced (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) :
    (linear n : ℝ≥0∞) * deficit s τ ≤ 32*m + linear n * JointMixedCost.cost s :=
  (mul_le_mul_right (bound hp hq s τ) _).trans (JointMixedCost.priced hn hp hq h s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeficit
