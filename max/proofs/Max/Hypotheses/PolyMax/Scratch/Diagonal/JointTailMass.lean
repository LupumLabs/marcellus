import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailNamed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayApart

/-! # An exact split of the original angular integral

Cover each personal exclusion by a measurable set of equal outer
area. Charge a position if any one of its arriving labels meets its
own cover. Every other position keeps all of its arriving labels.
Distinct positions on the same bearing still count separately.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMass

open Electrostatics Level RaySurface RayAtlas RayAngle RayTrace RayDirection RayReached
open RayIntegral RayPartition JointTailNamed Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {S : Set Space}

def cover (E : Fin m → Set Plane) (j : Fin m) := toMeasurable volume (E j)

theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q)
    (s : Sample p q 0 z) (E : Fin m → Set Plane) :
    RayApart.charge p q (S ∩ marked s (cover E)) ≤ ∑ j, volume (E j) := by
  obtain ⟨A⟩ := exists_atlas hp hq 0
  let f (j) := (cover E j).indicator (1 : Plane → ℝ≥0∞)
  have mh (j) : MeasurableSet (cover E j) := measurableSet_toMeasurable ..
  have mf (j) : Measurable (f j) := measurable_one.indicator (mh j)
  have val (j) : volume (E j) = ∫⁻ a, f j a := by
    rw [← measure_toMeasurable (μ := volume) (E j)]
    exact (lintegral_indicator_one (mh j)).symm
  simp_rw [val]
  rw [← lintegral_finsetSum _ (fun j _ => mf j)]
  apply lintegral_mono_ae
  filter_upwards [RayPanels.generic A] with a good
  have eq : (∑ j, f j a) = ↑(Finset.univ.filter fun j => a ∈ cover E j).card := by
    simp [f,indicator,Finset.sum_boole]
  change number _ _ a * RayBudget.window a ≤ ∑ j, f j a
  rw [eq]
  by_cases inwin : a ∈ RayBudget.square
  · rw [RayBudget.window,indicator_of_mem inwin,Pi.one_apply,mul_one]
    exact JointTailNamed.per_ray s _ sub good
  rw [RayBudget.window,indicator_of_notMem inwin,mul_zero]
  exact bot_le

def remaining (s : Sample p q 0 z) (E : Fin m → Set Plane) (S : Set Space) :=
  S \ marked s (cover E)

omit [NeZero n] in
theorem measured (s : Sample p q 0 z) (E : Fin m → Set Plane) (ms : MeasurableSet S) :
    MeasurableSet (remaining s E S) :=
  ms.diff (JointTailNamed.measured s fun _ => measurableSet_toMeasurable ..)

omit [NeZero n] in
theorem skip (s : Sample p q 0 z) (E : Fin m → Set Plane) {x : Space}
    (h : x ∈ remaining s E S) {j : Fin m} (r : arrives s j x) :
    bearing p q x ∉ E j :=
  fun e => h.2 ⟨j,r,subset_toMeasurable volume (E j) e⟩

omit [NeZero n] in
theorem split (s : Sample p q 0 z) (E : Fin m → Set Plane)
    (sub : S ⊆ Domain p q) (A : Atlas S) :
    RayApart.charge p q S = RayApart.charge p q (remaining s E S) +
      RayApart.charge p q (S ∩ marked s (cover E)) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have mm := ms.inter (JointTailNamed.measured s
    (show ∀ j, MeasurableSet (cover E j) from fun _ => measurableSet_toMeasurable ..))
  have eq : S \ (S ∩ marked s (cover E)) = remaining s E S := by
    unfold remaining
    grind
  rw [RayApart.charge,angular A sub RayBudget.measurable,
    RayApart.split A sub inter_subset_left mm,eq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMass
