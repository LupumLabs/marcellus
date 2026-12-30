import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral

/-! # Count how many merges reuse each remaining bias position

An incidence records a sending site, even when two different starts
arriving at the same bias position stop under that transfer. The two
physical deformations use the same named starts. Their terminal
positions are not identified.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOverlap

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open JointMixedStar
open JointMixedWeight JointMixedIntegral RayIntegral RaySurface RayAngle RayAtlas
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def reuse (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :=
  overlap (senders j) (fun i => common s τ i j)

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : MeasurableSet (remaining s τ) := by
  have ms := RayPruneSectionDebit.measured hp hq s τ (linear n) (bits n) (bits n)
  exact ms.diff (JointTailSparse.measured s ms (level n) (rooms n))

theorem joint (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) : MeasurableSet (common s τ i j) := by
  have eq : common s τ i j = remaining s τ ∩
      ⋃ k, {y | arrives s k y} ∩ {_y : Space | stopsAt p q i j (z k)} := by
    ext y
    simp [JointMixedReached.common]
  rw [eq]
  exact (measured hp hq s τ).inter (MeasurableSet.iUnion fun k =>
    (JointTailNamed.measurable s k).inter (MeasurableSet.const _))

theorem subset (s : Sample p q 0 z) (τ : ℝ) : remaining s τ ⊆ ends s :=
  fun _ hy => (JointTailCrowd.subset s hy.1).1.1

theorem atlas (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : Nonempty (Atlas (remaining s τ)) := by
  obtain ⟨A⟩ := RayReached.charts hp hq 0 s
  exact ⟨trim A (subset s τ) (measured hp hq s τ)⟩

theorem budget (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : rest s τ ≤ m := by
  apply le_trans _ (JointCoulomb.actual hp hq s (linear n)).1
  exact RayApart.mono p q fun _ hy => (JointTailCrowd.subset s hy.1).1

variable {w : Fin (maxCount n) → Space}

theorem exact_bill (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 w) (τ : ℝ) (j : Fin n) :
    bill s τ j = value p q (remaining s τ) (fun y => reuse s τ j y) := by
  obtain ⟨A⟩ := atlas hp hq s τ
  exact (JointMixedIntegral.identity (T := senders j) (V := fun i => common s τ i j)
    A ((subset s τ).trans (RayReached.sub s)) (fun _ _ _ h => h.1)
    (fun i _ => joint hp hq s τ i j)).symm

theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 w) (τ : ℝ) (j : Fin n) (k : ℕ)
    (cap : ∀ y ∈ remaining s τ, reuse s τ j y ≤ k) :
    bill s τ j ≤ ↑(k*maxCount n : ℕ) := by
  rw [exact_bill hp hq,Nat.cast_mul]
  exact (upper _ _ _ _ k fun y hy => by exact_mod_cast cap y hy).trans
    (mul_le_mul_right (budget hp hq s τ) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOverlap
