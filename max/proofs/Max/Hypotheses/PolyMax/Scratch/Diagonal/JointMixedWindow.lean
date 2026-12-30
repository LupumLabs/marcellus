import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMiss

/-! # One ordinary bearing for all donors at explicit cost

Take any observation window inside the unit square. If its area is at least 1/h,
one ordinary direction misses at most h times the angular deficit.
An additional null exception can be chosen after fixing the array.
Use the whole square to keep the original price.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWindow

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
open JointMixedMiss
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m h : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {τ : ℝ} {U : Set Plane} {P : Plane → Prop}

theorem pick (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (ms : NullMeasurableSet U volume)
    (sub : U ⊆ RayBudget.square) (size : 1 ≤ (h:ℝ≥0∞) * volume U)
    (ae : ∀ᵐ a : Plane ∂volume, P a) :
    ∃ a ∈ U, a ∈ RayBudget.square ∧ Good p q (dir a) ∧ P a ∧
      ((miss s τ a).card : ℝ≥0∞) ≤ h * deficit s τ := by
  obtain ⟨A⟩ := RayAtlas.exists_atlas hp hq 0
  have generic := (RayPanels.generic A).and ae
  have nz : volume U ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at size
    exact one_pos.not_ge size
  have found : ∃ k, ∃ a ∈ U, Good p q (dir a) ∧ P a ∧ (miss s τ a).card = k := by
    obtain ⟨a,mem,good,ok⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz
      (ae_restrict_of_ae generic)
    exact ⟨_,a,mem,good,ok,rfl⟩
  obtain ⟨a,mem,good,ok,eq⟩ := Nat.find_spec found
  refine ⟨a,mem,sub mem,good,ok,?_⟩
  have low : volume U * (Nat.find found : ℝ≥0∞) ≤ deficit s τ := by
    rw [← lintegral_indicator_one₀ ms,← lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _),
      ← JointMixedMiss.identity hp hq]
    apply lintegral_mono_ae
    filter_upwards [generic] with b hb
    by_cases inside : b ∈ U
    · rw [indicator_of_mem inside,Pi.one_apply,one_mul]
      exact Nat.cast_le.mpr (Nat.find_min' found ⟨b,inside,hb.1,hb.2,rfl⟩)
    simp [indicator_of_notMem inside]
  rw [eq]
  exact (le_mul_of_one_le_left' size).trans (by
    rw [mul_assoc]
    exact mul_le_mul_right low _)

theorem square (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) :
    ∃ a ∈ RayBudget.square, Good p q (dir a) ∧ ((miss s τ a).card : ℝ≥0∞) ≤ deficit s τ := by
  have size : 1 ≤ ((1:ℕ):ℝ≥0∞) * volume RayBudget.square := by simp [JointMixedMiss.unit]
  obtain ⟨a,mem,_,g,_,le⟩ := pick hp hq s τ JointMixedMiss.square.nullMeasurableSet
    (Subset.refl _) size
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨a,mem,g,by simpa using le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWindow
