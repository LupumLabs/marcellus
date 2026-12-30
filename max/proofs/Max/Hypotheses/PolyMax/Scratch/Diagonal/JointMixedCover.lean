import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIntegral
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedArrival

/-! # A finite family may cover a remaining set only on ordinary bearings

The cover is allowed to overlap. A separately paid measurable part
is charged only once. No restriction is imposed on the exceptional
bearings of zero area.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCover

open Electrostatics RaySurface RayIntegral RayAtlas RayAngle RayPartition
open RayDirection JointMixedWeight JointMixedIntegral MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {S U E : Set Space} {V : ι → Set Space} {T : Finset ι}

theorem cover (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (A : Atlas S) (dom : S ⊆ Domain p q) (sub : ∀ i ∈ T, V i ⊆ S)
    (meas : ∀ i ∈ T, MeasurableSet (V i)) (inc : U ⊆ S)
    (hit : ∀ y ∈ U, Good p q (dir (bearing p q y)) → ∃ i ∈ T, y ∈ V i) :
    RayApart.charge p q U ≤ ∑ i ∈ T, RayApart.charge p q (V i) := by
  obtain ⟨B⟩ := RayAtlas.exists_atlas hp hq 0
  rw [← identity A dom sub meas]
  unfold value RayApart.charge
  apply lintegral_mono_ae
  filter_upwards [RayPanels.generic B] with a good
  rw [← JointMixedWeight.indicator _ _ inc]
  apply mul_le_mul_left
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hy : y.val ∈ U
  · obtain ⟨i,hi,mem⟩ := hit _ hy (by
      rw [show bearing p q y.val = a from y.property.2]
      exact good)
    rw [indicator_of_mem hy]
    have pos : 1 ≤ overlap T V y.val :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,mem⟩⟩
    change (1 : ℝ≥0∞) ≤ ↑(overlap T V y.val)
    exact_mod_cast pos
  rw [indicator_of_notMem hy]
  exact bot_le

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (A : Atlas S) (dom : S ⊆ Domain p q) (sub : ∀ i ∈ T, V i ⊆ S)
    (meas : ∀ i ∈ T, MeasurableSet (V i)) (inc : U ⊆ S)
    (mu : MeasurableSet U) (me : MeasurableSet E)
    (hit : ∀ y ∈ U, y ∉ E → Good p q (dir (bearing p q y)) → ∃ i ∈ T, y ∈ V i) :
    RayApart.charge p q U ≤ (∑ i ∈ T, RayApart.charge p q (V i)) + RayApart.charge p q E := by
  let B := trim A inc mu
  have us := inc.trans dom
  have eq : RayApart.charge p q U =
      RayApart.charge p q (U \ (U ∩ E)) + RayApart.charge p q (U ∩ E) := by
    rw [RayApart.charge,angular B us RayBudget.measurable,
      RayApart.split B us inter_subset_left (mu.inter me)]
  rw [eq]
  exact add_le_add (cover hp hq A dom sub meas (fun _ h => inc h.1)
    (fun y h => hit y h.1 fun hy => h.2 ⟨h.1,hy⟩)) (RayApart.mono p q inter_subset_right)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCover
