import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral

/-! # Count repeated charges by the area above each threshold

All sets in the sum live on the same atlas. No measurability or
finiteness of the individual fibers is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLayers

open Electrostatics RaySurface RayIntegral RayAtlas RayAngle RayPartition
open JointMixedWeight JointMixedIntegral MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {V : ι → Set Space} {T : Finset ι}

def layer (S : Set Space) (T : Finset ι) (V : ι → Set Space) (l : ℕ) :=
  {y ∈ S | l < overlap T V y}

theorem measured (ms : MeasurableSet S)
    (meas : ∀ i ∈ T, MeasurableSet (V i)) (l : ℕ) :
    MeasurableSet (layer S T V l) := by
  have eq : overlap T V = fun y => ∑ i ∈ T, (V i).indicator (1 : Space → ℕ) y := by
    ext y
    simp [overlap,Set.indicator,Finset.sum_boole]
  have mob : Measurable (overlap T V) := by
    rw [eq]
    exact Finset.measurable_sum T fun i hi => measurable_one.indicator (meas i hi)
  exact ms.inter (measurableSet_lt measurable_const mob)

theorem point (T : Finset ι) (V : ι → Set Space) {y : Space} (hy : y ∈ S) :
    overlap (Finset.range T.card) (layer S T V) y = overlap T V y := by
  have size : overlap T V y ≤ T.card := Finset.card_filter_le _ _
  have eq : (Finset.range T.card).filter (fun l => y ∈ layer S T V l) =
      Finset.range (overlap T V y) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_range,layer,mem_setOf_eq]
    exact ⟨fun h => h.2.2,fun h => ⟨h.trans_le size,hy,h⟩⟩
  rw [overlap,eq,Finset.card_range]

theorem sum (A : Atlas S) (dom : S ⊆ Domain p q) (ms : MeasurableSet S)
    (sub : ∀ i ∈ T, V i ⊆ S) (meas : ∀ i ∈ T, MeasurableSet (V i)) :
    ∑ i ∈ T, RayApart.charge p q (V i) =
      ∑ l ∈ Finset.range T.card, RayApart.charge p q (layer S T V l) := by
  rw [← identity A dom sub meas,
    ← identity (T := Finset.range T.card) (V := layer S T V) A dom
      (fun _ _ _ hy => hy.1) (fun l _ => measured ms meas l)]
  unfold value
  apply lintegral_congr
  intro a
  congr 1
  unfold weighted
  apply tsum_congr
  intro y
  exact congrArg (Nat.cast (R := ℝ≥0∞)) (point T V y.property.1).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLayers
