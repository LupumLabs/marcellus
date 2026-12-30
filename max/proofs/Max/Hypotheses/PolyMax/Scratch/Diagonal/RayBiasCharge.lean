import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasReach

/-! # A uniform strip gives absolute angular charge

The physical preimage count includes multiplicities and opposite
orientations. Each represented direction in the strip contributes
at least one. Only the open square carries weight.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCharge

open Electrostatics Level RaySurface RayAngle RayAtlas RayIntegral RayPartition
open RayDirection RayBiasReach RayReached Set Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {T : Set Space} {η : ℝ}

theorem represented (high : 0 < η) (s : Sample p q 0 z)
    (all : ∀ a ∈ strip η, ∃ x, Accessible (dir a) s x ∧ x ∈ T) :
    ENNReal.ofReal (1-η) ≤ RayApart.charge p q (ends s ∩ T) := by
  let V : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo η 1
  have vol : ∫⁻ a, V.indicator (1 : Plane → ℝ≥0∞) a = ENNReal.ofReal (1-η) := by
    rw [lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    simp
  rw [← vol,RayApart.charge]
  apply lintegral_mono
  intro a
  by_cases h : a ∈ V
  · have inside : a ∈ RayBudget.square := ⟨h.1,high.trans h.2.1,h.2.2⟩
    simp only [indicator_of_mem h,RayBudget.window,indicator_of_mem inside,Pi.one_apply,mul_one]
    obtain ⟨x,e,u⟩ := all a ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
    obtain ⟨mem,val⟩ := (fiber s).mpr e
    have sub : {x} ⊆ (ends s ∩ T) ∩ bearing p q ⁻¹' {a} :=
      singleton_subset_iff.mpr ⟨⟨mem,u⟩,val⟩
    simpa [number] using ENat.toENNReal_mono (encard_mono sub)
  rw [indicator_of_notMem h]
  exact bot_le

theorem area (high : 0 < η) (s : Sample p q 0 z)
    (all : ∀ a ∈ strip η, ∃ x, Accessible (dir a) s x ∧ x ∈ T)
    (mt : MeasurableSet T) (A : Atlas (ends s)) :
    ENNReal.ofReal (1-η) ≤ RaySpatial.mass p q A T := by
  rw [RaySpatial.apply A (RayReached.sub s) mt]
  exact represented high s all

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCharge
