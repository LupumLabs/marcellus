import Navier.SwappedFace.Jets

/-! A universal lateral clearance bound through the axial finish slab. -/

open Filter MeasureTheory Set

namespace Navier.SwappedFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.ZeroNormalFace (Trace mix mix_le_max mix_pos)
open Navier.JunctionContinuation (ac_on_subinterval ac_strict_add ae_on_subinterval)

private theorem nonnegative_of_positive_derivative_when_negative {f : ℝ → ℝ} {stop : ℝ}
    (ac : AbsolutelyContinuousOnInterval f 0 stop) (initial : 0 ≤ f 0)
    (derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), f t < 0 → 0 < deriv f t) :
    ∀ t ∈ Icc 0 stop, 0 ≤ f t := by
  intro t inside
  by_contra! negative
  let nonnegativeTimes := {s ∈ Icc (0 : ℝ) t | 0 ≤ f s}
  have continuous : ContinuousOn f (Icc 0 t) := by
    rw [← uIcc_of_le inside.1]
    exact (ac_on_subinterval ac le_rfl inside.1 inside.2).continuousOn
  have compact : IsCompact nonnegativeTimes :=
    continuous.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨last, greatest⟩ := compact.exists_isGreatest
    ⟨0, ⟨⟨le_rfl, inside.1⟩, initial⟩⟩
  have lastIn := greatest.1.1
  have before : last < t := lt_of_le_of_ne lastIn.2 (fun eq ↦ negative.not_ge (eq ▸ greatest.1.2))
  have rising : ∀ᵐ s ∂volume.restrict (Ioo last t), 0 < deriv f s := by
    filter_upwards [ae_on_subinterval derivative lastIn.1 inside.2,
      ae_restrict_mem measurableSet_Ioo] with s hs interior
    apply hs
    by_contra! nonnegative
    exact interior.1.not_ge (greatest.2 ⟨⟨lastIn.1.trans interior.1.le, interior.2.le⟩, nonnegative⟩)
  exact negative.not_ge (greatest.1.2.trans (ac_strict_add before
    (ac_on_subinterval ac lastIn.1 before.le inside.2) rising).le)

namespace Jets

/-- The lower barrier comes from the positive launch rates. The upper barrier
uses both named derivatives of `2*x-y` at its boundary, on the whole slab. -/
theorem lateral_wedge {jets : Jets} (ordered : jets.Ordered) {finish : ℝ}
    (smallFinish : jets.lowerAxial.intercept +
      2 * (jets.lowerAxial.slope - jets.upperAxial.slope) * finish < 2 * jets.upperAxial.intercept)
    (path : Trace jets.field) (startX : path.x 0 = 0) (startY : path.y 0 = 0)
    (slab : ∀ t ∈ Icc 0 path.stop, path.x t ≤ finish) :
    ∀ t ∈ Icc 0 path.stop, 0 ≤ path.y t ∧ path.y t ≤ 2 * path.x t := by
  let slopeGap := jets.lowerAxial.slope - jets.upperAxial.slope
  let damping := fun t ↦ Real.exp (-jets.lowerAxial.slope * t)
  let height := fun t ↦ 2 * path.x t - path.y t
  let weightedHeight := fun t ↦ damping t * height t
  have dampingSmooth : ContDiff ℝ 1 damping := by unfold damping; fun_prop
  have acHeight : AbsolutelyContinuousOnInterval weightedHeight 0 path.stop :=
    dampingSmooth.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      ((path.acX.const_mul 2).fun_sub path.acY)
  have nonnegative := nonnegative_coordinates ordered path startX startY
  have rises : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop),
      weightedHeight t < 0 → 0 < deriv weightedHeight t := by
    filter_upwards [path.dynamics, ae_restrict_mem measurableSet_Ioo] with t laws inTime below
    have inside := Ioo_subset_Icc_self inTime
    let forcingA := 2 * jets.lowerAxial.intercept - jets.upperAxial.intercept + 2 * slopeGap * path.x t
    let forcingB := 2 * jets.upperAxial.intercept - jets.lowerAxial.intercept - 2 * slopeGap * path.x t
    let slope := mix (path.weight t) jets.upperAxial.slope jets.lowerAxial.slope
    have forcingAPos : 0 < forcingA := by
      dsimp only [forcingA]
      have extra := mul_nonneg (by dsimp only [slopeGap]; linarith [ordered.slopeLt] :
        0 ≤ 2 * slopeGap) (nonnegative t inside).1
      linarith [ordered.interceptPos, ordered.interceptLt]
    have forcingBPos : 0 < forcingB := by
      dsimp only [forcingB]
      have bound := mul_le_mul_of_nonneg_left (slab t inside)
        (by dsimp only [slopeGap]; linarith [ordered.slopeLt] : 0 ≤ 2 * slopeGap)
      exact sub_pos.mpr (by linarith)
    have heightDeriv : HasDerivAt height
        (mix (path.weight t) forcingA forcingB + slope * height t) t := by
      apply ((laws.2.1.const_mul 2).sub laws.2.2.1).congr_deriv
      simp only [height, forcingA, forcingB, slope, slopeGap, field, mix, AffineFlow.rate]
      ring
    have dampingDeriv : HasDerivAt damping (damping t * -jets.lowerAxial.slope) t := by
      simpa only [damping, Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-jets.lowerAxial.slope * t)).comp t
          ((hasDerivAt_id t).const_mul (-jets.lowerAxial.slope))
    have weightedDeriv : HasDerivAt weightedHeight
        (damping t * (mix (path.weight t) forcingA forcingB +
          (slope - jets.lowerAxial.slope) * height t)) t := by
      apply (dampingDeriv.fun_mul heightDeriv).congr_deriv
      ring
    have slopeLe : slope ≤ jets.lowerAxial.slope := by
      have bound := mix_le_max laws.1 (a := jets.upperAxial.slope) (b := jets.lowerAxial.slope)
      rwa [max_eq_right ordered.slopeLt.le] at bound
    have heightNeg : height t < 0 := by
      apply lt_of_not_ge
      intro heightNonneg
      exact below.not_ge (mul_nonneg (Real.exp_pos _).le heightNonneg)
    rw [weightedDeriv.deriv]
    exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
      (mix_pos laws.1 forcingAPos forcingBPos)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr slopeLe) heightNeg.le))
  have weightedNonneg := nonnegative_of_positive_derivative_when_negative acHeight
    (by simp [weightedHeight, height, startX, startY]) rises
  intro t ht
  exact ⟨(nonnegative t ht).2,
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (weightedNonneg t ht))⟩

theorem lateral_clearance {jets : Jets} (ordered : jets.Ordered) {finish : ℝ}
    (smallFinish : jets.lowerAxial.intercept +
      2 * (jets.lowerAxial.slope - jets.upperAxial.slope) * finish < 2 * jets.upperAxial.intercept)
    (finishClear : 2 * finish < 1 / 2) (path : Trace jets.field)
    (startX : path.x 0 = 0) (startY : path.y 0 = 0)
    (slab : ∀ t ∈ Icc 0 path.stop, path.x t ≤ finish) :
    ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  intro t ht
  have bounds := lateral_wedge ordered smallFinish path startX startY slab t ht
  exact ⟨by linarith [bounds.1], bounds.2.trans_lt
    ((mul_le_mul_of_nonneg_left (slab t ht) (by norm_num)).trans_lt finishClear)⟩

end Jets
end Navier.SwappedFace
