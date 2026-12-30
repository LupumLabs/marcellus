import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHits
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRate

/-! # Pay two spherical faces per nearest prefix on the original residue

The exact angular charge lost from the residual set is at most 4n².
Every test concerns one of the original arriving paths and one of the
two fixed radii attached to an ordered pair of source labels. There is
no dependence on the spatial aspect ratio.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDebit

open Electrostatics Level RaySurface RayIntegral RayAngle RayAtlas
open RayPruneSectionHits RayPruneSectionInterval JointTailSlice JointTailTally
open JointTailDebit JointTailChord Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m d L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

abbrev Label (n : ℕ) := Fin n × Fin n × Bool

def radius (p : Fin n → Space) (q : Fin n → ℝ) (M : ℕ) (i : Label n) :=
  if i.2.2 then right p i.1 i.2.1 M else left p q i.1 i.2.1 M

def paid (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  residue s τ d L K ∩ ⋃ i : Label n,
    seen s (p i.1) (radius p q (bits L K) i) L K

def rest (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  residue s τ d L K \ paid s τ d L K

theorem before (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    MeasurableSet (residue s τ d L K) :=
  JointTailMass.measured s _ (JointTailGrid.measured hp hq s τ d L K)

theorem billed (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    MeasurableSet (paid s τ d L K) :=
  (before hp hq s τ d L K).inter (MeasurableSet.iUnion fun _ => RayPruneSectionHits.measured ..)

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    MeasurableSet (rest s τ d L K) :=
  (before hp hq s τ d L K).diff (billed hp hq s τ d L K)

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    due s τ d L K = RayApart.charge p q (rest s τ d L K) +
      RayApart.charge p q (paid s τ d L K) ∧
      RayApart.charge p q (paid s τ d L K) ≤ ↑(4*n^2 : ℕ) := by
  have sub : residue s τ d L K ⊆ core s τ d := fun _ h => h.1.1
  have dom : residue s τ d L K ⊆ Domain p q := fun _ h => RayReached.sub s (sub h).1.1
  obtain ⟨A⟩ := charts hp hq s τ d
  have B := trim A sub (before hp hq s τ d L K)
  refine ⟨?_,?_⟩
  · rw [due,RayApart.charge,RayIntegral.angular B dom RayBudget.measurable,
      RayApart.split B dom (show paid s τ d L K ⊆ residue s τ d L K from inter_subset_left)
        (billed hp hq s τ d L K)]
    rfl
  have card : Fintype.card (Label n) * 2 = 4*n^2 := by simp [Label]; ring
  rw [← card]
  apply JointTailTally.charge hp hq s (inter_subset_left.trans dom)
    (P := fun a i => face p q (p i.1) (radius p q (bits L K) i) L K a)
    _ (fun a _ _ => cap ..)
  intro y hy
  obtain ⟨i,h⟩ := mem_iUnion.mp hy.2
  exact ⟨i,collect s h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDebit
