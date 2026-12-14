import Navier.SwappedFace.Jets

/-! A guarded, strictly early pure trace below the endpoint gate. -/

open Filter MeasureTheory Set

namespace Navier.SwappedFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.ZeroNormalFace (Trace)
open Navier.JunctionContinuation (ac_evolve ac_strict_add)

private theorem evolve_lt_of_rate_order {fast slow : AffineFlow} {stop : ℝ}
    (stopPos : 0 < stop) (slowPos : 0 < slow.intercept)
    (rateOrder : ∀ x ≥ 0, slow.rate x < fast.rate x) :
    slow.evolve 0 stop < fast.evolve 0 stop := by
  let damping := fun t ↦ Real.exp (-fast.slope * t)
  let gap := fun t ↦ damping t * (fast.evolve 0 t - slow.evolve 0 t)
  have dampingSmooth : ContDiff ℝ 1 damping := by unfold damping; fun_prop
  have acGap : AbsolutelyContinuousOnInterval gap 0 stop :=
    dampingSmooth.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      ((ac_evolve fast 0 0 stop).fun_sub (ac_evolve slow 0 0 stop))
  have derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), 0 < deriv gap t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have dampingDeriv : HasDerivAt damping (damping t * (-fast.slope)) t := by
      simpa only [damping, Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-fast.slope * t)).comp t ((hasDerivAt_id t).const_mul (-fast.slope))
    have gapDeriv : HasDerivAt gap
        (damping t * (fast.rate (slow.evolve 0 t) - slow.rate (slow.evolve 0 t))) t := by
      apply (dampingDeriv.fun_mul
        ((fast.hasDerivAt_evolve_rate 0 t).sub (slow.hasDerivAt_evolve_rate 0 t))).congr_deriv
      simp only [AffineFlow.rate, Pi.sub_apply]
      ring
    have slowNonneg : 0 ≤ slow.evolve 0 t := by
      simpa only [AffineFlow.evolve_zero] using (evolve_strictMono slowPos).monotone ht.1.le
    rw [gapDeriv.deriv]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (rateOrder _ slowNonneg))
  have strict := ac_strict_add stopPos acGap derivative
  have start : gap 0 = 0 := by simp [gap]
  rw [start] at strict
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp strict)

namespace Jets

/-- The faster named trace gives a nonempty ordinary deadline section and misses
strictly below the closed gate. Its guard clearance is proved up to first finish. -/
theorem named_finish_below_gate {jets : Jets} (ordered : jets.Ordered) {finish : ℝ}
    (finishPos : 0 < finish) (finishClear : finish < 1 / 2) :
    ∃ path : Trace jets.field, path.Named ∧ path.FirstFinish (jets.problem finish) ∧
      path.stop < (jets.problem finish).deadline ∧ path.y path.stop < finish := by
  have lowerInterceptPos := ordered.interceptPos.trans ordered.interceptLt
  have lowerSlopePos := ordered.slopePos.trans ordered.slopeLt
  let pureTime := affineClock jets.lowerAxial finish
  have pureTimePos : 0 < pureTime := affineClock_pos lowerInterceptPos lowerSlopePos finishPos
  let path := Trace.constantMode jets.field .a 0 0 0 pureTime pureTimePos.le
  have endX : path.x path.stop = finish :=
    evolve_affineClock lowerInterceptPos lowerSlopePos finishPos
  have startX : path.x 0 = 0 := jets.lowerAxial.evolve_zero 0
  have startY : path.y 0 = 0 := jets.upperAxial.evolve_zero 0
  have monotoneX : Monotone path.x := (evolve_strictMono lowerInterceptPos).monotone
  have monotoneY : Monotone path.y := (evolve_strictMono ordered.interceptPos).monotone
  have miss : path.y path.stop < finish := endX ▸
    evolve_lt_of_rate_order pureTimePos ordered.interceptPos (fun _ ↦ upper_rate_lt_lower ordered)
  have referencePos := mean_intercept_pos ordered
  have referenceStrict := evolve_strictMono referencePos
  have referenceEnd : jets.mean.evolve 0 (affineClock jets.mean finish) = finish :=
    evolve_affineClock referencePos (mean_slope_pos ordered) finishPos
  have meanBefore : jets.mean.evolve 0 pureTime < finish := by
    calc
      _ < jets.lowerAxial.evolve 0 pureTime := by
        refine evolve_lt_of_rate_order pureTimePos referencePos (fun x nonneg ↦ ?_)
        have less := upper_rate_lt_lower ordered nonneg
        simp only [mean, AffineFlow.rate] at less ⊢
        linarith
      _ = finish := endX
  have beforeDeadline : path.stop < (jets.problem finish).deadline := by
    change pureTime < affineClock jets.mean finish
    apply referenceStrict.lt_iff_lt.mp
    rwa [referenceEnd]
  have inSlab : ∀ t ∈ Icc 0 path.stop, path.x t ∈ Icc (jets.problem finish).x0
      (jets.problem finish).xf := by
    intro t ht
    change path.x t ∈ Icc (0 : ℝ) finish
    exact ⟨startX ▸ monotoneX ht.1, endX ▸ monotoneX ht.2⟩
  have clear : ∀ t ∈ Icc 0 path.stop, path.y t ∈ Ioo (jets.problem finish).sideLo
      (jets.problem finish).sideHi := by
    intro t ht
    have nonneg : 0 ≤ path.y t := startY ▸ monotoneY ht.1
    exact ⟨by dsimp only [problem]; linarith, (monotoneY ht.2).trans_lt (miss.trans finishClear)⟩
  exact ⟨path, Trace.constantMode_named _ _ _ _ _ _ _,
    path.firstFinish_of_axial_rates_pos (jets.problem finish) startX startY
      ((⟨0, jets.field.normalSlope .a⟩ : AffineFlow).evolve_zero 0) endX inSlab
      (fun mode _ hx ↦ axialRates_pos ordered mode hx.1) clear beforeDeadline.le,
    beforeDeadline, miss⟩

end Jets
end Navier.SwappedFace
