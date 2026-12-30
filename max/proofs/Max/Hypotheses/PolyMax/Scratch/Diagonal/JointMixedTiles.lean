import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOwners
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMenu
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOriginal

/-! # A localized angular charge for one component and one sender set

Every position in a tile is reached by a regular path of an original
start in the indicated component. That one start stops in every one
of the listed transfers. Positions in the annular debit are removed
before choosing the component or the sending sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTiles

open Electrostatics Level Challenge Resolution JointWeakFloor JointTailNamed
open JointMixedReached JointMixedProfile JointMixedOverlap JointMixedStar
open JointPolynomialCrowd JointPolynomialPrice JointTailRoster JointTailComponent
open RayDirection RayReached RaySurface RayAngle RayAtlas RayIntegral
open JointMixedMenu JointMixedOwners RayPruneSectionOriginal
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space} {τ : ℝ} {y : Space} {j : Fin n} {k : ℕ}

def tile (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (v : Slot n) :=
  owned s (leftOver s τ) j v.1 v.2

def amount (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (v : Slot n) :=
  RayApart.charge p q (tile s τ j v)

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (v : Slot n) :
    MeasurableSet (tile s τ j v) :=
  JointMixedOwners.measured s (JointTailMass.measured s _
    (JointMixedOverlap.measured hp hq s τ)) j v.1 v.2

theorem select (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (hy : y ∈ events s τ j (2*k)) (miss : y ∉ paid s τ)
    (good : Good p q (dir (bearing p q y))) :
    ∃ v ∈ menu p hq j k, y ∈ tile s τ j v := by
  obtain ⟨a,D,arr,mem,sub⟩ := JointMixedOwners.select s hy good
  obtain ⟨hit,inc⟩ := entry hq j mem (Level.zero_iff.mp (s.reg a)).1
  exact ⟨_,hit,⟨hy.1,fun h => miss ⟨hy.1,h⟩⟩,a,arr,inc,sub⟩

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (k : ℕ) :
    JointMixedProfile.price s τ j (2*k) ≤
      (∑ v ∈ menu p hq j k, amount s τ j v) + ↑(32*n^3 : ℕ) := by
  obtain ⟨A⟩ := JointMixedOverlap.atlas hp hq s τ
  have ms := JointMixedOverlap.measured hp hq s τ
  have mu : MeasurableSet (events s τ j (2*k)) :=
    JointMixedLayers.measured (T := senders j) (V := fun i => common s τ i j) ms
      (fun i _ => joint hp hq s τ i j) _
  have me : MeasurableSet (paid s τ) := ms.inter
    (JointTailNamed.measured s fun _ => measurableSet_toMeasurable ..)
  exact (JointMixedCover.debit (T := menu p hq j k) (V := tile s τ j)
    hp hq A ((JointMixedOverlap.subset s τ).trans (RayReached.sub s))
    (fun _ _ _ h => h.1.1) (fun v _ => measured hp hq s τ j v)
    (fun _ h => h.1) mu me fun _ => select hq s).trans
      (add_le_add le_rfl (balance hp hq s τ).2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTiles
