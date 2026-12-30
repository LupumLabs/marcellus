import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBearings
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHigh

/-! # Missing original starts on a common bearing

Use the same square and the same linear-depth remainder as in the
weighted estimate. The integral of the number of missed labels equals
the sum of their angular deficits. No independence is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMiss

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
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space}

def absent (s : Sample p q 0 z) (τ : ℝ) (x : Space) :=
  RayBudget.square \ seen s τ x

def miss (s : Sample p q 0 z) (τ : ℝ) (a : Plane) :=
  (rows s).filter fun x => a ∈ absent s τ x

theorem square : MeasurableSet RayBudget.square :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem unit : volume RayBudget.square = 1 :=
  (lintegral_indicator_one square).symm.trans RayBudget.unit

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (τ : ℝ) (hx : x ∈ rows s) : NullMeasurableSet (absent s τ x) volume :=
  square.nullMeasurableSet.diff (JointMixedBearings.measured hp hq s τ hx)

theorem complement (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (τ : ℝ) (hx : x ∈ rows s) :
    volume (absent s τ x) = 1 - JointMixedRoot.weight s τ x := by
  have sub : seen s τ x ⊆ RayBudget.square := fun _ h => h.1
  rw [absent,measure_sdiff sub (JointMixedBearings.measured hp hq s τ hx)
    ((measure_mono sub).trans_lt (unit.trans_lt ENNReal.one_lt_top)).ne,unit,
    JointMixedBearings.area hp hq s τ hx]

theorem identity (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (τ : ℝ) : (∫⁻ a, ((miss s τ a).card : ℝ≥0∞)) = deficit s τ := by
  let f (x : Space) := (absent s τ x).indicator (1 : Plane → ℝ≥0∞)
  have eq : (fun a => ((miss s τ a).card : ℝ≥0∞)) =
      fun a => ∑ x ∈ rows s, f x a := by
    funext a
    simp [miss,f,Set.indicator]
  have meas (x) (hx : x ∈ rows s) : AEMeasurable (f x) volume :=
    aemeasurable_const.indicator₀ (measured hp hq s τ hx)
  rw [eq,lintegral_finsetSum' _ meas,deficit]
  exact Finset.sum_congr rfl fun _ hx => (lintegral_indicator_one₀
    (measured hp hq s τ hx)).trans (complement hp hq s τ hx)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMiss
