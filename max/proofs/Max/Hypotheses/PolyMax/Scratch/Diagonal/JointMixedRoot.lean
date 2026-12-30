import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOwners

/-! # Angular weight and transfer losses attached to each original root

Use the unchanged linear-depth remainder, after all the personal
exclusions and the previously priced geometric parts. Each physical
root is counted once. A loss means its own regular continuation stops.
It does not count births or assert a net change in the final inventory.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {S : Set Space} {x : Space}

def trace (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (x : Space) :=
  {y ∈ S | ((1:unitInterval),y) ∈ closure (route p q x (field p q y))}

def weight (s : Sample p q 0 z) (τ : ℝ) (x : Space) :=
  RayApart.charge p q (trace p q (remaining s τ) x)

def losses (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (send p q j x).card

def weighted (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :=
  ∑ x ∈ rows s, (losses p q j x : ℝ≥0∞) * weight s τ x

def total (s : Sample p q 0 z) (j : Fin n) :=
  ∑ x ∈ rows s, losses p q j x

def heavy (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :=
  ∑ x ∈ (rows s).filter (fun x => l ≤ losses p q j x), weight s τ x

omit [NeZero n] in
theorem size (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    losses p q j x ≤ n-1 :=
  (Finset.card_filter_le ..).trans_eq (JointMixedStar.count j)

omit [NeZero n] in
theorem measured (s : Sample p q 0 z) (ms : MeasurableSet S) (hx : x ∈ rows s) :
    MeasurableSet (trace p q S x) := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact ms.inter (JointTailNamed.measurable s a)

theorem one (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (hx : x ∈ rows s) : weight s τ x ≤ 1 := by
  let u : Fin 1 → Space := fun _ => x
  have a : Sample p q 0 u :=
    ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => Level.zero_iff.mpr (regular s x hx)⟩
  have sub : trace p q (remaining s τ) x ⊆ ends a := by
    intro y hy
    exact (RayReached.iff a).mpr
      ⟨RayReached.sub s (JointMixedOverlap.subset s τ hy.1),0,hy.2⟩
  apply (RayApart.mono p q sub).trans
  obtain ⟨A⟩ := RayReached.charts hp hq 0 a
  rw [RayApart.charge,angular A (RayReached.sub a) RayBudget.measurable]
  simpa using (RayFinite.actual hp hq 0 a A).1

theorem cheaper (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) : weighted s τ j ≤ total s j := by
  rw [total,Nat.cast_sum]
  exact Finset.sum_le_sum fun x hx => (mul_le_mul_right (one hp hq s τ hx) _).trans_eq
    (mul_one _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot
