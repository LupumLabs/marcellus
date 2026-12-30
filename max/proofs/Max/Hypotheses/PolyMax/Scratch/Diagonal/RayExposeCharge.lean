import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeStrip

/-! # Upper charge on the full critical locus near the limiting fold

Every direction outside a thin strip has at most one preimage in the
model ball. The remaining strip costs at most twice its area, including
any critical sheets with arbitrarily small field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeCharge

open Electrostatics RayExposeLocal RayBiasSites RayBiasReach RayExposeStrip
open RayAngle RaySurface RayAtlas RayIntegral RayPartition RayBudget
open Metric Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {η r t : ℝ} {a : Plane} {S : Set Space}

theorem at_most_one (high : 0 < η)
    (h : Region sites (charges t) (closedBall 0 r) (modelFor high))
    (sub : S ⊆ closedBall 0 r) (legal : S ⊆ Domain sites (charges t)) (ha : a ∈ strip η) :
    number S (bearing sites (charges t)) a ≤ 1 := by
  have low (x) (hx : x ∈ S) : ‖x‖ ≤ r := by
    simpa only [mem_closedBall,dist_zero_right] using sub hx
  have bound : (S ∩ bearing sites (charges t) ⁻¹' {a}).encard ≤ 1 := by
    apply encard_le_one_iff.mpr
    rintro x y ⟨hx,vx⟩ ⟨hy,vy⟩
    exact RayExposeStrip.unique high h ha (low x hx) (low y hy)
      (position.mpr ⟨legal hx,vx⟩) (position.mpr ⟨legal hy,vy⟩)
  simpa [number] using ENat.toENNReal_mono bound

theorem upper (high : 0 < η)
    (h : Region sites (charges t) (closedBall 0 r) (modelFor high))
    (sub : S ⊆ closedBall 0 r) (legal : S ⊆ Domain sites (charges t)) :
    RayApart.charge sites (charges t) S ≤ 1 + ENNReal.ofReal η := by
  let T : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo 0 η
  have vol : ∫⁻ a, T.indicator (1 : Plane → ℝ≥0∞) a = ENNReal.ofReal η := by
    rw [lintegral_indicator_one (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    simp
  rw [RayApart.charge,← RayBudget.unit,← vol,← lintegral_add_left RayBudget.measurable]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ square
  · have w : window a = 1 := indicator_of_mem ha _
    by_cases out : η ≤ a.2
    · have ok : a ∈ strip η := ⟨Ioo_subset_Icc_self ha.1,out,ha.2.2.le⟩
      simp only [w,mul_one]
      exact (at_most_one high h sub legal ok).trans le_self_add
    have hit : a ∈ T := ⟨ha.1,ha.2.1,lt_of_not_ge out⟩
    have all := support h sub (fun _ hx => (legal hx).1)
    simp only [w,mul_one,indicator_of_mem hit,Pi.one_apply,one_add_one_eq_two]
    exact RayExpose.fiber all (Subset.refl _) legal a
  have w : window a = 0 := indicator_of_notMem ha _
  simp [w]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeCharge
