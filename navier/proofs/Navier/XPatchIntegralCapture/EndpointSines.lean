import Navier.XPatchIntegralCapture.Funs
import Navier.XPatchRatioEndCapture.Meaning
import Navier.Grid3.XPatchPressure

/-! The actual tangent endpoint calls at the cell-centred slot. -/

open Aeneas Aeneas.Std Result NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.EndpointSines

open cartesian.stokes3.stress.patch (RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (PatchWeight3 trig)
open Navier.Grid3.XPatchPressure (angle)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

local notation "Q" => (2 : ℝ) ^ 48

private theorem sine_of_relative (turn relative : Ratio) (count index mode : Usize)
    (reduced : turn.n.val < turn.d.val) (bounded : turn.d.val ≤ 2 ^ 64)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2 ^ 53) (inside : index.val < count.val)
    (relativeCall : Ratio.relative turn index count 1#u8 = ok (.Ok relative)) :
    ∃ rotated : Ratio, Ratio.mode relative mode = ok rotated ∧
      ∃ cosine sine : PatchWeight3, trig rotated = ok (.Ok (Array.make 2#usize [cosine,sine])) ∧
        let target := Real.sin (angle count.val mode.val ((turn.n.val : ℝ) / turn.d.val) ⟨index.val,inside⟩)
        (sine.lower.val : ℝ) / Q ≤ target ∧ target ≤ (sine.upper.val : ℝ) / Q := by
  let displacement : ℝ := (turn.n.val : ℝ) / turn.d.val - ((index.val : ℝ) + 1 / 2) / count.val
  obtain ⟨expected, called, relativeReduced, _, relativeBound, relativeValue⟩ :=
    RatioRelative.relative_slot_zero_returns turn index count reduced bounded countMin countCap inside
  have same : relative = expected := core.result.Result.Ok.inj (Result.ok.inj (relativeCall.symm.trans called))
  subst relative
  change (expected.n.val : ℝ) / expected.d.val =
    if 0 ≤ displacement then displacement else displacement + 1 at relativeValue
  obtain ⟨rotated, modeCall, denominator, _, modeReduced, modeValue⟩ :=
    RatioMode.mode_returns expected mode relativeReduced
  have modeBound : rotated.d.val ≤ 2 ^ 118 := by rw [denominator]; exact relativeBound
  obtain ⟨cosine,sine,trigCall,_,sineBounds⟩ := WeightTrig.trig_returns rotated modeReduced modeBound
  let k := mode.val * expected.n.val / expected.d.val
  have shift : 2 * Real.pi * ((rotated.n.val : ℝ) / rotated.d.val) + (k : ℝ) * (2 * Real.pi) =
      2 * Real.pi * ((mode.val : ℝ) * ((expected.n.val : ℝ) / expected.d.val)) := by
    rw [modeValue]
    unfold k
    ring
  have exactPhase : Real.sin (2 * Real.pi * ((rotated.n.val : ℝ) / rotated.d.val)) =
      Real.sin (angle count.val mode.val ((turn.n.val : ℝ) / turn.d.val) ⟨index.val,inside⟩) := by
    calc
      _ = Real.sin (2 * Real.pi * ((mode.val : ℝ) * ((expected.n.val : ℝ) / expected.d.val))) := by
        rw [← shift, Real.sin_add_nat_mul_two_pi]
      _ = _ := by
        rw [relativeValue]
        change Real.sin (2 * Real.pi * ((mode.val : ℝ) * (if 0 ≤ displacement then displacement else displacement + 1))) =
          Real.sin (2 * Real.pi * (mode.val : ℝ) * displacement)
        split
        · congr 1
          ring
        · rw [show 2 * Real.pi * ((mode.val : ℝ) * (displacement + 1)) =
              2 * Real.pi * (mode.val : ℝ) * displacement + (mode.val : ℝ) * (2 * Real.pi) by ring,
            Real.sin_add_nat_mul_two_pi]
  exact ⟨rotated, modeCall, cosine, sine, trigCall,
    sineBounds.1.trans_eq exactPhase, exactPhase.symm.le.trans sineBounds.2⟩

private theorem sine_ignores_end_wrap {n m : ℕ} (total : ℝ) (i : Fin n) :
    Real.sin (angle n m (if total < 1 then total else total - 1) i) = Real.sin (angle n m total i) := by
  split
  · rfl
  · rw [show angle n m (total - 1) i = angle n m total i - (m : ℝ) * (2 * Real.pi) by unfold angle; ring,
      Real.sin_sub_nat_mul_two_pi]

/-- The two original tangent endpoint phases and exactly the sine interval at
    index one of each emitted `trig` array, for every requested mode. -/
theorem endpoint_sines_return (start : RationalTurn3) (span : TurnSpan3) (count index : Usize)
    (reduced : start.numerator.val < start.denominator.val)
    (spanPositive : 0 < span.numerator.val) (spanUnit : span.numerator.val ≤ span.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2 ^ 53) (inside : index.val < count.val) :
    let startValue : ℝ := (start.numerator.val : ℝ) / start.denominator.val
    let spanValue : ℝ := (span.numerator.val : ℝ) / span.denominator.val
    ∃ turn ending beginRelative endRelative : Ratio,
      Ratio.turn start = ok turn ∧ Ratio.end start span = ok (.Ok ending) ∧
      Ratio.relative turn index count 1#u8 = ok (.Ok beginRelative) ∧
      Ratio.relative ending index count 1#u8 = ok (.Ok endRelative) ∧
      ∀ mode : Usize, ∃ beginMode endMode : Ratio, ∃ cosine₀ first cosine₁ last : PatchWeight3,
        Ratio.mode beginRelative mode = ok beginMode ∧ trig beginMode = ok (.Ok (Array.make 2#usize [cosine₀,first])) ∧
        Ratio.mode endRelative mode = ok endMode ∧ trig endMode = ok (.Ok (Array.make 2#usize [cosine₁,last])) ∧
        ((first.lower.val : ℝ) / Q ≤ Real.sin (angle count.val mode.val startValue ⟨index.val,inside⟩) ∧
          Real.sin (angle count.val mode.val startValue ⟨index.val,inside⟩) ≤ (first.upper.val : ℝ) / Q) ∧
        ((last.lower.val : ℝ) / Q ≤ Real.sin (angle count.val mode.val (startValue + spanValue) ⟨index.val,inside⟩) ∧
          Real.sin (angle count.val mode.val (startValue + spanValue) ⟨index.val,inside⟩) ≤ (last.upper.val : ℝ) / Q) := by
  let turn : Ratio := ⟨core.convert.num.FromU128U32.from start.numerator,
    core.convert.num.FromU128U32.from start.denominator⟩
  have turnCall : Ratio.turn start = ok turn := rfl
  have num : turn.n.val = start.numerator.val := core.convert.num.FromU128U32.from_val_eq _
  have den : turn.d.val = start.denominator.val := core.convert.num.FromU128U32.from_val_eq _
  have turnReduced : turn.n.val < turn.d.val := by rwa [num, den]
  have turnBound : turn.d.val ≤ 2 ^ 64 := by
    rw [den]
    exact start.denominator.le_max.trans (by decide)
  obtain ⟨ending, endCall, endReduced, _, endBound, _, endValue⟩ :=
    Navier.XPatchRatioEndCapture.end_returns start span reduced spanPositive spanUnit
  obtain ⟨beginRelative, beginCall, _⟩ :=
    RatioRelative.relative_slot_zero_returns turn index count turnReduced turnBound countMin countCap inside
  obtain ⟨endRelative, endRelCall, _⟩ :=
    RatioRelative.relative_slot_zero_returns ending index count endReduced endBound countMin countCap inside
  refine ⟨turn, ending, beginRelative, endRelative, turnCall, endCall, beginCall, endRelCall, ?_⟩
  intro mode
  obtain ⟨beginMode, beginModeCall, cosine₀, first, firstCall, firstBounds⟩ :=
    sine_of_relative turn beginRelative count index mode turnReduced turnBound countMin countCap inside beginCall
  obtain ⟨endMode, endModeCall, cosine₁, last, lastCall, lastBounds⟩ :=
    sine_of_relative ending endRelative count index mode endReduced endBound countMin countCap inside endRelCall
  refine ⟨beginMode, endMode, cosine₀, first, cosine₁, last,
    beginModeCall, firstCall, endModeCall, lastCall, ?_, ?_⟩
  · simpa only [num, den] using firstBounds
  · simpa only [endValue, sine_ignores_end_wrap] using lastBounds

end Navier.XPatchIntegralCapture.EndpointSines

/-- info: 'Navier.XPatchIntegralCapture.EndpointSines.endpoint_sines_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.EndpointSines.endpoint_sines_return
