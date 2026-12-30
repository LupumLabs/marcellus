import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPartition

/-! # The planar area formula with multiplicity

The identity is for any nonnegative measurable test weight and can
include infinite values. Oppositely oriented sheets over the same
direction are counted separately. The planar parameter domains may be
arbitrary measurable sets.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayArea

open RaySurface RayPanels RayPartition Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {D : Set Plane} {F : Plane → Plane} {w : Plane → ℝ≥0∞}

def density (F : Plane → Plane) (y : Plane) := ENNReal.ofReal |(fderiv ℝ F y).det|

theorem regular_part (P : Pieces D F) (meas : MeasurableSet D) (w : Plane → ℝ≥0∞) :
    ∫⁻ y in D, density F y * w (F y) =
      ∑' j, ∫⁻ y in P.part j, density F y * w (F y) := by
  let U := ⋃ j, P.part j
  have hm : MeasurableSet U := MeasurableSet.iUnion P.measurable
  have hs : U ⊆ D := iUnion_subset P.sub
  have zero : ∫⁻ y in D \ U, density F y * w (F y) = 0 := by
    refine (setLIntegral_congr_fun (meas.diff hm) (g := fun _ => 0) ?_).trans lintegral_zero
    intro y h
    simp [density,P.omitted y h]
  conv_lhs => rw [← sdiff_union_of_subset hs,lintegral_union hm disjoint_sdiff_left,
    zero,zero_add]
  exact lintegral_iUnion P.measurable P.disjoint _

theorem weighted (P : Pieces D F) (diff : ∀ y ∈ D, ContDiffAt ℝ 1 F y) (w : Plane → ℝ≥0∞) :
    (fun a => number D F a * w a) =ᵐ[volume]
      fun a => ∑' j, (F '' P.part j).indicator w a := by
  filter_upwards [sard diff] with a reg
  rw [P.count reg,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro j
  by_cases mem : a ∈ F '' P.part j <;> simp [mem]

theorem images (P : Pieces D F) (diff : ∀ y ∈ D, ContDiffAt ℝ 1 F y)
    (hw : Measurable w) (j : ℕ) : Measurable ((F '' P.part j).indicator w) :=
  hw.indicator ((P.measurable j).image_of_continuousOn_injOn
    (fun y hy => (diff y (P.sub j hy)).continuousAt.continuousWithinAt) (P.injective j))

theorem measurable (meas : MeasurableSet D) (diff : ∀ y ∈ D, ContDiffAt ℝ 1 F y)
    (hw : Measurable w) :
    AEMeasurable (fun a => number D F a * w a) volume := by
  obtain ⟨P⟩ := exists_pieces meas diff
  exact (Measurable.tsum (images P diff hw)).aemeasurable.congr
    (weighted P diff w).symm

theorem formula (meas : MeasurableSet D) (diff : ∀ y ∈ D, ContDiffAt ℝ 1 F y)
    (hw : Measurable w) :
    ∫⁻ a, number D F a * w a = ∫⁻ y in D, density F y * w (F y) := by
  obtain ⟨P⟩ := exists_pieces meas diff
  rw [lintegral_congr_ae (weighted P diff w),lintegral_tsum
    (fun j => (images P diff hw j).aemeasurable),regular_part P meas]
  refine tsum_congr fun j => ?_
  have hd (y) (hy : y ∈ P.part j) := diff y (P.sub j hy)
  have hm := (P.measurable j).image_of_continuousOn_injOn
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (P.injective j)
  rw [lintegral_indicator hm]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul (f' := fderiv ℝ F) volume
    (P.measurable j)
    (fun y h => ((hd y h).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (P.injective j) w

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayArea
