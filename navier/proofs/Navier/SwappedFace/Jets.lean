import Navier.ZeroNormalFace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Swapped tangential affine laws on a shared interior face. -/

open Filter MeasureTheory Set

namespace Navier.SwappedFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.ZeroNormalFace (Field Mode Problem Trace mix)

noncomputable section

/-- The two lateral laws exchange the two axial laws. The common normal slope
is determined by conservation in both cells. -/
structure Jets where
  lowerAxial : AffineFlow
  upperAxial : AffineFlow

namespace Jets

def field (jets : Jets) : Field where
  axial := fun
    | .a => jets.lowerAxial
    | .b => jets.upperAxial
  lateral := fun
    | .a => jets.upperAxial
    | .b => jets.lowerAxial
  normalSlope := fun _ ↦ -(jets.lowerAxial.slope + jets.upperAxial.slope)

structure Ordered (jets : Jets) : Prop where
  interceptPos : 0 < jets.upperAxial.intercept
  interceptLt : jets.upperAxial.intercept < jets.lowerAxial.intercept
  slopePos : 0 < jets.upperAxial.slope
  slopeLt : jets.upperAxial.slope < jets.lowerAxial.slope

def mean (jets : Jets) : AffineFlow :=
  ⟨(jets.lowerAxial.intercept + jets.upperAxial.intercept) / 2,
    (jets.lowerAxial.slope + jets.upperAxial.slope) / 2⟩

def halfInterceptGap (jets : Jets) : ℝ :=
  (jets.lowerAxial.intercept - jets.upperAxial.intercept) / 2

def halfSlopeGap (jets : Jets) : ℝ :=
  (jets.lowerAxial.slope - jets.upperAxial.slope) / 2

def determinant (jets : Jets) : ℝ :=
  jets.lowerAxial.slope * jets.upperAxial.intercept -
    jets.upperAxial.slope * jets.lowerAxial.intercept

theorem halfInterceptGap_pos {jets : Jets} (ordered : jets.Ordered) :
    0 < jets.halfInterceptGap := div_pos (sub_pos.mpr ordered.interceptLt) (by norm_num)

theorem halfSlopeGap_pos {jets : Jets} (ordered : jets.Ordered) :
    0 < jets.halfSlopeGap := div_pos (sub_pos.mpr ordered.slopeLt) (by norm_num)

theorem mean_intercept_pos {jets : Jets} (ordered : jets.Ordered) : 0 < jets.mean.intercept :=
  div_pos (add_pos (ordered.interceptPos.trans ordered.interceptLt) ordered.interceptPos)
    (by norm_num)

theorem mean_slope_pos {jets : Jets} (ordered : jets.Ordered) : 0 < jets.mean.slope :=
  div_pos (add_pos (ordered.slopePos.trans ordered.slopeLt) ordered.slopePos) (by norm_num)

theorem reference_rates_pos {jets : Jets} (ordered : jets.Ordered) (mode : Mode) :
    0 < (jets.field.axial mode).rate 0 := by
  cases mode
  · simpa [field, AffineFlow.rate] using ordered.interceptPos.trans ordered.interceptLt
  · simpa [field, AffineFlow.rate] using ordered.interceptPos

theorem axialRates_pos {jets : Jets} (ordered : jets.Ordered) (mode : Mode) {x : ℝ}
    (nonneg : 0 ≤ x) : 0 < (jets.field.axial mode).rate x := by
  cases mode
  · exact add_pos_of_pos_of_nonneg (ordered.interceptPos.trans ordered.interceptLt)
      (mul_nonneg (ordered.slopePos.trans ordered.slopeLt).le nonneg)
  · exact add_pos_of_pos_of_nonneg ordered.interceptPos (mul_nonneg ordered.slopePos.le nonneg)

theorem upper_rate_lt_lower {jets : Jets} (ordered : jets.Ordered) {x : ℝ}
    (nonneg : 0 ≤ x) : jets.upperAxial.rate x < jets.lowerAxial.rate x :=
  add_lt_add_of_lt_of_le ordered.interceptLt
    (mul_le_mul_of_nonneg_right ordered.slopeLt.le nonneg)

private theorem mix_complement (weight a b : ℝ) : mix (1 - weight) a b = mix weight b a := by
  unfold mix
  ring

/-- Exchanging the two coordinates exchanges the two labels. -/
def reflect {jets : Jets} (path : Trace jets.field) : Trace jets.field where
  stop := path.stop
  x := path.y
  y := path.x
  z := path.z
  weight := fun t ↦ 1 - path.weight t
  stop_nonneg := path.stop_nonneg
  acX := path.acY
  acY := path.acX
  acZ := path.acZ
  measurableWeight := measurable_const.sub path.measurableWeight
  dynamics := path.dynamics.mono fun t laws ↦ by
    refine ⟨⟨by linarith [laws.1.2], by linarith [laws.1.1]⟩, ?_, ?_, ?_⟩
    · simpa only [field, mix_complement] using laws.2.2.1
    · simpa only [field, mix_complement] using laws.2.1
    · simpa only [field, mix_complement] using laws.2.2.2

theorem nonnegative_coordinates {jets : Jets} (ordered : jets.Ordered) (path : Trace jets.field)
    (startX : path.x 0 = 0) (startY : path.y 0 = 0) :
    ∀ t ∈ Icc 0 path.stop, 0 ≤ path.x t ∧ 0 ≤ path.y t := by
  intro t inside
  exact ⟨path.axial_no_backtracking startX (reference_rates_pos ordered) t inside,
    (reflect path).axial_no_backtracking startY (reference_rates_pos ordered) t inside⟩

end Jets

/-- Exact elapsed time from the local origin to a positive axial coordinate
for a positive intercept and nonnegative slope. Constant flow takes `finish / intercept`. -/
def affineClock (flow : AffineFlow) (finish : ℝ) : ℝ :=
  if flow.slope = 0 then finish / flow.intercept
  else Real.log (1 + flow.slope * finish / flow.intercept) / flow.slope

theorem evolve_affineClock_of_zero_slope {flow : AffineFlow} {finish : ℝ}
    (interceptPos : 0 < flow.intercept) (slopeZero : flow.slope = 0) :
    flow.evolve 0 (affineClock flow finish) = finish := by
  rw [AffineFlow.evolve_of_zero_slope slopeZero, affineClock, if_pos slopeZero]
  simp only [AffineFlow.rate, mul_zero, add_zero, zero_add]
  field_simp [interceptPos.ne']

example : affineClock (⟨1, 0⟩ : AffineFlow) 1 = 1 := by
  norm_num [affineClock]

theorem affineClock_pos {flow : AffineFlow} {finish : ℝ}
    (interceptPos : 0 < flow.intercept) (slopePos : 0 < flow.slope) (finishPos : 0 < finish) :
    0 < affineClock flow finish := by
  rw [affineClock, if_neg slopePos.ne']
  exact div_pos (Real.log_pos (by linarith [div_pos (mul_pos slopePos finishPos) interceptPos]))
    slopePos

theorem evolve_affineClock {flow : AffineFlow} {finish : ℝ}
    (interceptPos : 0 < flow.intercept) (slopePos : 0 < flow.slope) (finishPos : 0 < finish) :
    flow.evolve 0 (affineClock flow finish) = finish := by
  have argumentPos : 0 < 1 + flow.slope * finish / flow.intercept := by positivity
  have scaled : flow.slope * affineClock flow finish =
      Real.log (1 + flow.slope * finish / flow.intercept) := by
    rw [affineClock, if_neg slopePos.ne']
    field_simp [slopePos.ne']
  rw [AffineFlow.evolve, if_neg slopePos.ne', scaled, Real.exp_log argumentPos]
  simp only [AffineFlow.rate, mul_zero, add_zero, zero_add]
  field_simp [interceptPos.ne', slopePos.ne']
  ring

theorem evolve_strictMono {flow : AffineFlow} (interceptPos : 0 < flow.intercept) :
    StrictMono (flow.evolve 0) := by
  have ratePos : 0 < AffineFlow.directed true (flow.rate 0) := by
    simpa only [AffineFlow.directed, AffineFlow.rate, mul_zero, add_zero, if_true] using interceptPos
  intro s t st
  simpa [AffineFlow.error, AffineFlow.directed] using
    (AffineFlow.strictMono_error_of_rate_pos (target := 0) ratePos) st

namespace Jets

def problem (jets : Jets) (finish : ℝ) : Problem where
  x0 := 0
  y0 := 0
  xf := finish
  sideLo := -(1 / 2)
  sideHi := 1 / 2
  gateLo := finish
  gateHi := 2 * finish
  deadline := affineClock jets.mean finish
  hold := affineClock jets.mean finish

end Jets

end

end Navier.SwappedFace
