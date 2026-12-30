import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDefect

/-! # Absolute angular multiplicity is countably subadditive

This applies to actual Borel sets of critical positions. It avoids
a per-chart factor when a spatial cover has countably many radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySpread

open RaySurface RayAtlas RayIntegral RayPanels RayPartition RayBudget RayApart
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Countable ι] {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {T : ι → Set Space}

theorem fibers (p : Fin n → Space) (q : Fin n → ℝ) (ms : MeasurableSet S)
    (mt : ∀ i, MeasurableSet (T i)) (cover : ∀ x ∈ S, ∃ i, x ∈ T i) (a : Plane) :
    number S (bearing p q) a ≤ ∑' i, number (T i) (bearing p q) a := by
  have hf := RayReached.field_measurable p q
  have hb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  have u := hb (measurableSet_singleton a)
  have incl : S ∩ bearing p q ⁻¹' {a} ⊆ ⋃ i, T i ∩ bearing p q ⁻¹' {a} := by
    rintro x ⟨hx,eq⟩
    obtain ⟨i,hit⟩ := cover x hx
    exact mem_iUnion.mpr ⟨i,hit,eq⟩
  have le := (measure_mono (μ := Measure.count) incl).trans (measure_iUnion_le _)
  simp_rw [Measure.count_apply (ms.inter u),fun i => Measure.count_apply ((mt i).inter u)] at le
  exact le

theorem charge_le (A : Atlas S) (sub : S ⊆ Domain p q) (inc : ∀ i, T i ⊆ S)
    (mt : ∀ i, MeasurableSet (T i)) (cover : ∀ x ∈ S, ∃ i, x ∈ T i) :
    charge p q S ≤ ∑' i, charge p q (T i) := by
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  have ae (i) : AEMeasurable (fun a => number (T i) (bearing p q) a * window a) volume := by
    let C := trim A (inc i) (mt i)
    simp_rw [count C,← ENNReal.tsum_mul_right]
    exact AEMeasurable.tsum fun j => RayArea.measurable (C.image j)
      (smooth C (differentiable ((inc i).trans sub)) j) measurable
  unfold RayApart.charge
  rw [← lintegral_tsum ae]
  apply lintegral_mono
  intro a
  dsimp only
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (fibers p q ms mt cover a) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySpread
