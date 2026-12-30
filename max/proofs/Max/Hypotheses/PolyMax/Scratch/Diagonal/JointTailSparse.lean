import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRoster
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEvery

/-! # An exact angular charge for all lightly occupied components

For the entire input set or any measured part of it, count each
distinct physical position with its original bearing. Several arrivals
at the same point give one position. The transfer to a label bound
uses almost everywhere uniqueness on the regular lift.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSparse

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale JointWeakFloor JointTailSlice
open JointTailNamed JointTailTrace JointTailComponent
open JointTailRoster RayPartition
open Finset Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d r u : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {S : Set Space} {τ : ℝ} {y : Space}

def marksFor (s : Sample p q 0 z) (r u : ℕ) (j : Fin m) :=
  {a ∈ RayBudget.square | j ∈ light s r u}

def sparse (s : Sample p q 0 z) (S : Set Space) (r u : ℕ) :=
  S ∩ marked s (marksFor s r u)

def crowded (s : Sample p q 0 z) (S : Set Space) (r u : ℕ) :=
  S \ sparse s S r u

theorem measured (s : Sample p q 0 z) (ms : MeasurableSet S) (r u : ℕ) :
    MeasurableSet (sparse s S r u) :=
  ms.inter (JointTailNamed.measured s fun _ =>
    (measurableSet_Ioo.prod measurableSet_Ioo).inter (MeasurableSet.const _))

theorem iff_light (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (hd : 2^r+25 ≤ d) (s : Sample p q 0 z)
    (sub : S ⊆ core s τ d) (hy : y ∈ S) :
    y ∈ sparse s S r u ↔ (roster z (cell p q r y)).card ≤ u := by
  have mem := sub hy
  constructor
  · rintro ⟨_,j,arr,_,hj⟩
    rw [← terminal hp hq h hd s mem arr]
    exact (mem_filter.mp hj).2
  obtain ⟨j,arr⟩ := ((RayReached.iff s).mp mem.1.1).2
  rw [← terminal hp hq h hd s mem arr]
  exact fun hj => ⟨hy,j,arr,mem.1.2.1,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (sub : S ⊆ core s τ d) (ms : MeasurableSet S) (r u : ℕ) :
    RayApart.charge p q S = RayApart.charge p q (crowded s S r u) +
      RayApart.charge p q (sparse s S r u) ∧
      RayApart.charge p q (sparse s S r u) ≤ ((light s r u).card : ℝ≥0∞) := by
  have dom : S ⊆ Domain p q := fun _ hy => RayReached.sub s (sub hy).1.1
  constructor
  · obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
    have B := trim A sub ms
    rw [RayApart.charge,RayIntegral.angular B dom RayBudget.measurable,
      RayApart.split B dom inter_subset_left (measured s ms r u)]
    rfl
  let E := marksFor s r u
  have inc : sparse s S r u ⊆ S ∩ marked s (JointTailMass.cover E) := by
    rintro y ⟨hy,j,arr,e⟩
    exact ⟨hy,j,arr,subset_toMeasurable volume (E j) e⟩
  apply ((RayApart.mono p q inc).trans (JointTailMass.bound hp hq dom s E)).trans_eq
  have eq (j) : volume (E j) = if j ∈ light s r u then 1 else 0 := by
    by_cases hj : j ∈ light s r u <;> simp [E,marksFor,hj,JointWeakEvery.unit]
  simp_rw [eq]
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSparse
