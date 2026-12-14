import Navier.XPatchIntegralCapture.IntegralLoop
import Navier.XPatchIntegralCapture.EndpointSines

/-! The original slot-zero tangent weight for either axis, from the admitted
u32 turn and span words through the final signed Q48 return. -/

open Aeneas Aeneas.Std Result NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralEnclosure

open cartesian.stokes3.stress.patch (RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.weights (integral PatchWeight3 WeightWork)
open Navier.Grid3.XPatchPressure (StoredWeight)
open Navier.XPatchWeightPointCapture.PointCharge (Covers)
open IntegralBase (spanValue)
open IntegralLoop (Refused Status)
open IntegralControl (band)
open IntegralPrefix (Processed phaseModes)

set_option autoImplicit false

/-- Full-turn routing compares the original unsigned span words. -/
theorem full_flag (span : TurnSpan3) :
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.is_full span =
      ok (decide (span.numerator.val = span.denominator.val)) := by
  have eqWords : span.numerator = span.denominator ↔ span.numerator.val = span.denominator.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [cartesian.stokes3.stress.patch.geometry.TurnSpan3.is_full,eqWords]

def Meaning (start : RationalTurn3) (span : TurnSpan3) (count : Usize) (index : Fin count.val)
    (initial current : WeightWork) (result : Status) : Prop :=
  match result with
  | .Ok weight =>
    StoredWeight.contains ⟨weight.lower,weight.upper⟩
      (Navier.Grid3.XPatchPressure.integral count.val ((start.numerator.val : ℝ)/start.denominator.val)
        (spanValue span) index) ∧
    if span.numerator.val = span.denominator.val then current = initial
    else Processed span initial current (band count)
  | .Err reason =>
    span.numerator.val ≠ span.denominator.val ∧
      ∃ visited completed, visited < band count ∧ Processed span initial completed visited ∧
        Refused span (visited+1) completed current reason

/-- A full turn has the analytic weight `1/count` and leaves work untouched.
    A shorter span returns the clamped outward interval and exact counts, or
    the first reached typed debit error. Every term uses the original words. -/
theorem integral_returns (start : RationalTurn3) (span : TurnSpan3) (count index : Usize) (initial : WeightWork)
    (reduced : start.numerator.val < start.denominator.val)
    (spanPositive : 0 < span.numerator.val) (spanUnit : span.numerator.val ≤ span.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) (inside : index.val < count.val)
    (observe : span.numerator.val ≠ span.denominator.val → Covers initial.budget (band count + phaseModes span (band count)))
    (modesFit : span.numerator.val ≠ span.denominator.val → initial.modes.val + band count ≤ U64.max)
    (callsFit : span.numerator.val ≠ span.denominator.val → initial.calls.val + 2 * phaseModes span (band count) ≤ U64.max) :
    ∃ result current, integral count index 1#u8 start span initial = ok (result,current,
        fun returned => {initial with budget := returned.budget}) ∧
      Meaning start span count ⟨index.val,inside⟩ initial current result := by
  obtain ⟨scale,numWord,numerator,denominator,baseLow,baseHigh,numCast,multiplied,denCast,loCall,base⟩ :=
    IntegralBase.base_returns span spanPositive spanUnit
  let startValue : ℝ := (start.numerator.val : ℝ)/start.denominator.val
  let cell : Fin count.val := ⟨index.val,inside⟩
  by_cases full : span.numerator.val = span.denominator.val
  · have denPos : 0 < (span.denominator.val : ℝ) := by exact_mod_cast spanPositive.trans_le spanUnit
    have spanOne : spanValue span = 1 := by unfold spanValue; rw [full, div_self denPos.ne']
    obtain ⟨weight,finished,enclosed⟩ := IntegralBase.full_turn_return span numerator denominator baseLow baseHigh base
      count startValue cell spanOne
    refine ⟨.Ok weight,initial,?_,⟨enclosed,by simp only [if_pos full]⟩⟩
    have mapped := congrArg (fun op : Result PatchWeight3 => do
      let w ← op
      ok ((core.result.Result.Ok w : Status),initial,fun returned : WeightWork => {initial with budget := returned.budget})) finished
    simp only [IntegralFinish.finish, bind_assoc, bind_tc_ok] at mapped
    simpa only [integral, cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
      cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator,
      numCast,multiplied,denCast,scale,loCall,base.ceilCall,full_flag,full,decide_true,bind_tc_ok,if_true] using mapped
  · obtain ⟨turn,ending,beginRelative,endRelative,turnCall,endCall,beginCall,endRelativeCall,allSines⟩ :=
      EndpointSines.endpoint_sines_return start span count index reduced spanPositive spanUnit countMin countCap inside
    have geom : IntegralLoop.Geometry span count startValue cell beginRelative endRelative := by
      refine ⟨spanPositive,spanUnit,countCap,fun m => ?_⟩
      obtain ⟨firstMode,lastMode,firstCosine,first,lastCosine,last,firstModeCall,firstTrig,lastModeCall,lastTrig,firstBound,lastBound⟩ :=
        allSines m
      exact ⟨first,last,⟨⟨firstMode,firstCosine,firstModeCall,firstTrig⟩,firstBound⟩,
        ⟨⟨lastMode,lastCosine,lastModeCall,lastTrig⟩,lastBound⟩⟩
    obtain ⟨⟨result,budget,modes,calls⟩,loopCall,outcome⟩ :=
      IntegralLoop.loop_returns geom base initial (observe full) (modesFit full) (callsFit full)
    let current : WeightWork := ⟨budget,modes,calls⟩
    refine ⟨result,current,?_,?_⟩
    · simp! only [integral,cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
        cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator,numCast,multiplied,denCast,
        scale,loCall,base.ceilCall,full_flag,full,decide_false,Bool.false_eq_true,if_false,
        bind_tc_ok,turnCall,beginCall,endCall,endRelativeCall,core.result.Result.Insts.CoreOpsTry.branch,loopCall,current]
    · obtain ⟨visited,completed,lower,upper,terms,prior,ended⟩ := outcome
      cases result with
      | Ok weight =>
        obtain ⟨allVisited,same,enclosed⟩ := ended
        subst visited
        refine ⟨enclosed,?_⟩
        rw [if_neg full]
        have currentEq : current = completed := same
        rw [currentEq]
        exact prior.processed
      | Err reason =>
        exact ⟨full,visited,completed,ended.1,prior.processed,ended.2⟩

end Navier.XPatchIntegralCapture.IntegralEnclosure

/-- info: 'Navier.XPatchIntegralCapture.IntegralEnclosure.integral_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralEnclosure.integral_returns
