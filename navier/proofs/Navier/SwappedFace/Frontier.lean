import Navier.SwappedFace.GeometricMean
import Navier.SwappedFace.Jets

/-! An inclusive deadline and closed gate with a relaxed-only endpoint. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.SwappedFace.Jets

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.ZeroNormalFace (Mode Trace mix)
open Navier.JunctionContinuation (ac_evolve exists_of_ae_on_interval)

variable {jets : Jets} {finish : ℝ}

/-- In the strict regime, a by-deadline hit is forced onto the diagonal for its
entire duration. At the zero determinant the terminal equality still follows. -/
theorem hit_at_critical_clock (ordered : jets.Ordered) (determinantNonpos : jets.determinant ≤ 0)
    (finishPos : 0 < finish) {path : Trace jets.field}
    (hit : path.Hits (jets.problem finish)) :
    path.stop = affineClock jets.mean finish ∧ path.y path.stop = finish ∧
      (jets.determinant < 0 → ∀ t ∈ Icc 0 path.stop, path.x t = path.y t) := by
  let origin := jets.halfInterceptGap
  let gain := jets.halfSlopeGap
  let shifted := fun x ↦ origin + gain * x
  let ref := jets.mean.evolve 0
  have originPos : 0 < origin := halfInterceptGap_pos ordered
  have gainPos : 0 < gain := halfSlopeGap_pos ordered
  have shiftMono : StrictMono shifted := fun _ _ lt ↦
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left lt gainPos)
  have acShift {f : ℝ → ℝ} (ac : AbsolutelyContinuousOnInterval f 0 path.stop) :
      AbsolutelyContinuousOnInterval (fun t ↦ shifted (f t)) 0 path.stop := by
    have smooth : ContDiff ℝ 1 (fun _ : ℝ ↦ origin) := contDiff_const
    exact smooth.contDiffOn.absolutelyContinuousOnInterval.fun_add (ac.const_mul gain)
  have coordinateNonneg := nonnegative_coordinates ordered path hit.first.startX hit.first.startY
  have shiftBounds : ∀ t ∈ Icc 0 path.stop,
      origin ≤ shifted (path.x t) ∧ origin ≤ shifted (path.y t) := by
    intro t ht
    simpa only [shifted, mul_zero, add_zero] using
      And.intro (shiftMono.monotone (coordinateNonneg t ht).1)
        (shiftMono.monotone (coordinateNonneg t ht).2)
  have laws : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop),
      HasDerivAt (fun s ↦ shifted (path.x s))
        (jets.determinant / 2 + (jets.mean.slope + (2 * path.weight t - 1) * gain) *
          shifted (path.x t)) t ∧
      HasDerivAt (fun s ↦ shifted (path.y s))
        (jets.determinant / 2 + (jets.mean.slope - (2 * path.weight t - 1) * gain) *
          shifted (path.y t)) t ∧
      HasDerivAt (fun s ↦ shifted (ref s))
        (jets.determinant / 2 + jets.mean.slope * shifted (ref t)) t := by
    filter_upwards [path.dynamics] with t law
    refine ⟨?_, ?_, ?_⟩
    · apply ((law.2.1.const_mul gain).const_add origin).congr_deriv
      simp only [shifted, origin, gain, halfInterceptGap, halfSlopeGap, determinant, mean, field,
        mix, AffineFlow.rate]
      ring
    · apply ((law.2.2.1.const_mul gain).const_add origin).congr_deriv
      simp only [shifted, origin, gain, halfInterceptGap, halfSlopeGap, determinant, mean, field,
        mix, AffineFlow.rate]
      ring
    · apply (((jets.mean.hasDerivAt_evolve_rate 0 t).const_mul gain).const_add origin).congr_deriv
      simp only [shifted, origin, gain, halfInterceptGap, halfSlopeGap, determinant, mean, ref,
        AffineFlow.rate]
      ring
  have startX : shifted (path.x 0) = shifted (ref 0) := by simp [ref, hit.first.startX, problem]
  have startY : shifted (path.y 0) = shifted (ref 0) := by simp [ref, hit.first.startY, problem]
  have comparison := geometricMean_comparison (hit.first.pos finishPos) originPos
    (div_nonpos_of_nonpos_of_nonneg determinantNonpos (by norm_num))
    (acShift path.acX) (acShift path.acY) (acShift (ac_evolve jets.mean 0 0 path.stop))
    shiftBounds startX startY laws
  have referenceStrict := evolve_strictMono (mean_intercept_pos ordered)
  have finishReference : ref (affineClock jets.mean finish) = finish :=
    evolve_affineClock (mean_intercept_pos ordered) (mean_slope_pos ordered) finishPos
  have refBound : ref path.stop ≤ finish := by
    rw [← finishReference]
    exact referenceStrict.monotone hit.byDeadline
  have finishX : path.x path.stop = finish := hit.first.finishX
  have finishY : finish ≤ path.y path.stop := hit.inGate.1
  have finishShiftPos : 0 < shifted finish :=
    add_pos_of_pos_of_nonneg originPos (mul_nonneg gainPos.le finishPos.le)
  have geomLower : shifted finish ≤ √(shifted (path.x path.stop) * shifted (path.y path.stop)) := by
    calc
      shifted finish = √(shifted finish * shifted finish) :=
        (Real.sqrt_mul_self finishShiftPos.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by
        rw [finishX]
        exact mul_le_mul_of_nonneg_left (shiftMono.monotone finishY) finishShiftPos.le)
  have refFinishEq : ref path.stop = finish := le_antisymm refBound
    (shiftMono.le_iff_le.mp (geomLower.trans comparison.1))
  have geomEq : √(shifted (path.x path.stop) * shifted (path.y path.stop)) =
      shifted (ref path.stop) := le_antisymm comparison.1 (refFinishEq ▸ geomLower)
  have durationEq : path.stop = affineClock jets.mean finish :=
    referenceStrict.injective (refFinishEq.trans finishReference.symm)
  have lateralEq : path.y path.stop = finish := by
    have productPos := mul_pos finishShiftPos
      (finishShiftPos.trans_le (shiftMono.monotone finishY))
    have square := Real.sq_sqrt productPos.le
    rw [finishX, refFinishEq] at geomEq
    rw [geomEq, sq] at square
    exact shiftMono.injective ((mul_left_cancel₀ finishShiftPos.ne' square).symm)
  exact ⟨durationEq, lateralEq, fun strict t inside ↦ shiftMono.injective
    (comparison.2 (div_neg_of_neg_of_pos strict (by norm_num)) geomEq t inside)⟩

/-- Every hit at a strict frontier uses exactly the equal physical weights almost
everywhere. The quantifier includes all measurable selections of one full trace. -/
theorem hit_requires_equal_weights (ordered : jets.Ordered) (determinantNeg : jets.determinant < 0)
    (finishPos : 0 < finish) {path : Trace jets.field}
    (hit : path.Hits (jets.problem finish)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), path.weight t = 1 / 2 := by
  have diagonal := (hit_at_critical_clock ordered determinantNeg.le finishPos hit).2.2 determinantNeg
  have coordinateNonneg := nonnegative_coordinates ordered path hit.first.startX hit.first.startY
  filter_upwards [path.dynamics, ae_restrict_mem measurableSet_Ioo] with t law inside
  have included := Ioo_subset_Icc_self inside
  have localEq : path.x =ᶠ[𝓝 t] path.y :=
    mem_of_superset (Icc_mem_nhds inside.1 inside.2) diagonal
  have derivativeEq := ((law.2.1.congr_of_eventuallyEq localEq.symm).deriv).symm.trans law.2.2.1.deriv
  have gapPos := upper_rate_lt_lower ordered (coordinateNonneg t included).2
  have cancel : (2 * path.weight t - 1) *
      (jets.lowerAxial.rate (path.y t) - jets.upperAxial.rate (path.y t)) = 0 := by
    simp only [field, diagonal t included, mix] at derivativeEq
    linear_combination derivativeEq
  have weightEq := (mul_eq_zero.mp cancel).resolve_right (sub_pos.mpr gapPos).ne'
  linarith

theorem no_named_hit (ordered : jets.Ordered) (determinantNeg : jets.determinant < 0)
    (finishPos : 0 < finish) {path : Trace jets.field} (named : path.Named) :
    ¬ path.Hits (jets.problem finish) := by
  intro hit
  have impossible : ∀ᵐ t ∂volume.restrict (Ioo 0 path.stop), False := by
    filter_upwards [named, hit_requires_equal_weights ordered determinantNeg finishPos hit]
      with t pure mixed
    rcases pure with a | b <;> linarith
  obtain ⟨_, _, contradiction⟩ := exists_of_ae_on_interval (hit.first.pos finishPos) impossible
  exact contradiction

/-- The equal physical blend has the same affine scalar flow in both tangential
coordinates. The shared face is invariant exactly. -/
noncomputable def referenceTrace (ordered : jets.Ordered) (finishPos : 0 < finish) :
    Trace jets.field where
  stop := affineClock jets.mean finish
  x := jets.mean.evolve 0
  y := jets.mean.evolve 0
  z := fun _ ↦ 0
  weight := fun _ ↦ 1 / 2
  stop_nonneg := (affineClock_pos (mean_intercept_pos ordered) (mean_slope_pos ordered) finishPos).le
  acX := ac_evolve _ _ _ _
  acY := ac_evolve _ _ _ _
  acZ := (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  measurableWeight := measurable_const
  dynamics := Filter.Eventually.of_forall fun t ↦ by
    refine ⟨by norm_num, ?_, ?_, by simpa using hasDerivAt_const t (0 : ℝ)⟩
    · apply (jets.mean.hasDerivAt_evolve_rate 0 t).congr_deriv
      simp only [mean, field, mix, AffineFlow.rate]
      ring
    · apply (jets.mean.hasDerivAt_evolve_rate 0 t).congr_deriv
      simp only [mean, field, mix, AffineFlow.rate]
      ring

theorem reference_hits (ordered : jets.Ordered) (finishPos : 0 < finish)
    (finishClear : finish < 1 / 2) :
    (referenceTrace ordered finishPos).Hits (jets.problem finish) := by
  let path := referenceTrace ordered finishPos
  have finishX : path.x path.stop = finish :=
    evolve_affineClock (mean_intercept_pos ordered) (mean_slope_pos ordered) finishPos
  have starts : path.x 0 = 0 := jets.mean.evolve_zero 0
  have increasing := (evolve_strictMono (mean_intercept_pos ordered)).monotone
  have inSlab : ∀ t ∈ Icc 0 path.stop, path.x t ∈ Icc (jets.problem finish).x0
      (jets.problem finish).xf := by
    intro t ht
    change path.x t ∈ Icc (0 : ℝ) finish
    exact ⟨starts ▸ increasing ht.1, finishX ▸ increasing ht.2⟩
  refine ⟨path.firstFinish_of_axial_rates_pos (jets.problem finish) starts starts rfl finishX inSlab
    (fun mode _ hx ↦ axialRates_pos ordered mode hx.1) ?_ le_rfl, le_rfl, ?_⟩
  · intro t ht
    have bounds : path.y t ∈ Icc (0 : ℝ) finish := inSlab t ht
    change path.y t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    exact ⟨by linarith [bounds.1], lt_of_le_of_lt bounds.2 finishClear⟩
  · exact ⟨finishX.ge, finishX.le.trans (by dsimp only [problem]; linarith)⟩

end Navier.SwappedFace.Jets
