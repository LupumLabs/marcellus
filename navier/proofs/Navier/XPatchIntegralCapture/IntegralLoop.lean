import Navier.XPatchIntegralCapture.IntegralPrefix
import Navier.XPatchIntegralCapture.WholePeriod

/-! Ordered prefixes, work observations and termination of the original tangent loop. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralLoop

open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open cartesian.stokes3.stress.patch (TurnSpan3 PatchTraction3Error)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (integral_loop PatchWeight3 WeightWork)
open Navier.Grid3.XPatchPressure (angle integral integratedMode StoredWeight)
open Navier.XPatchWeightPointCapture.PointCharge (Covers covers_after)
open IntegralBase (Base spanValue)
open IntegralMode (Contribution SineCall)
open IntegralControl
open IntegralPrefix

set_option autoImplicit false

local notation "scaleWord" => 281474976710656#i128

structure Geometry (span : TurnSpan3) (count : Usize) (start : ℝ) (index : Fin count.val)
    (beginRelative endRelative : Ratio) : Prop where
  spanPositive : 0 < span.numerator.val
  spanUnit : span.numerator.val ≤ span.denominator.val
  countCap : count.val ≤ 2^53
  sines : ∀ m : Usize, ∃ first last : PatchWeight3,
    SineCall beginRelative m (Real.sin (angle count.val m.val start index)) first ∧
    SineCall endRelative m (Real.sin (angle count.val m.val (start + spanValue span) index)) last

/-- The first reached refusal. A failed amount-two debit occurs only on a
    non-whole mode and retains the previous phase counter. -/
inductive Refused (span : TurnSpan3) (m : ℕ) : WeightWork → WeightWork → PatchTraction3Error → Prop
  | first (before : WeightWork) (after : Stokes3Budget) (error : Stokes3Error)
      (refused : Debit before.budget 1#usize (.Err error) after) :
      Refused span m before {before with budget := after} (.Stokes error)
  | second (before current : WeightWork) (middle after : Stokes3Budget) (error : Stokes3Error)
      (nonwhole : ¬wholePeriod span m)
      (firstDebit : Debit before.budget 1#usize (.Ok ()) middle)
      (secondDebit : Debit middle 2#usize (.Err error) after)
      (budget : current.budget = after) (modes : current.modes.val = before.modes.val + 1)
      (calls : current.calls = before.calls) :
      Refused span m before current (.Stokes error)

abbrev Status := core.result.Result PatchWeight3 PatchTraction3Error
abbrev Returned := Status × Stokes3Budget × U64 × U64
private abbrev State := Stokes3Budget × U64 × U64 × I128 × I128 × Usize

def Outcome (span : TurnSpan3) (count : Usize) (start : ℝ) (index : Fin count.val)
    (initial : WeightWork) (baseLow baseHigh : I128) (returned : Returned) : Prop :=
  let (result, budget, modes, calls) := returned
  let current : WeightWork := ⟨budget,modes,calls⟩
  ∃ visited completed lower upper terms,
    Prefix span count start index initial completed baseLow baseHigh lower upper visited terms ∧
      match result with
      | .Ok weight => visited = band count ∧ current = completed ∧
          StoredWeight.contains ⟨weight.lower,weight.upper⟩ (integral count.val start (spanValue span) index)
      | .Err error => visited < band count ∧ Refused span (visited+1) completed current error

/-- The count of non-whole modes grows with the completed prefix. -/
theorem phaseModes_mono (span : TurnSpan3) : Monotone (phaseModes span) :=
  monotone_nat_of_le_succ fun k => by rw [phaseModes_next]; omega

private theorem loop_spec {span : TurnSpan3} {count : Usize} {start : ℝ} {index : Fin count.val}
    {beginRelative endRelative : Ratio} (geom : Geometry span count start index beginRelative endRelative)
    {numerator denominator baseLow baseHigh : I128} (base : Base span numerator denominator baseLow baseHigh)
    (initial : WeightWork) (observe : Covers initial.budget (band count + phaseModes span (band count)))
    (modesFit : initial.modes.val + band count ≤ U64.max) (callsFit : initial.calls.val + 2 * phaseModes span (band count) ≤ U64.max) :
    integral_loop scaleWord count span initial.budget initial.modes initial.calls numerator denominator
      baseLow baseHigh beginRelative endRelative 1#usize ⦃ returned => Outcome span count start index initial baseLow baseHigh returned ⦄ := by
  have countPositive : 0 < count.val := Nat.zero_lt_of_lt index.isLt
  have bandCap : band count ≤ 2^52 := by have := geom.countCap; unfold band; omega
  have denPositive := geom.spanPositive.trans_le geom.spanUnit
  have spanNonneg : 0 ≤ spanValue span := by unfold spanValue; positivity
  obtain ⟨less,limit,subtract,halve,limitValue⟩ := band_words count countPositive
  unfold integral_loop
  apply loop.spec_decr_nat
    (measure := fun state : State => band count + 1 - state.2.2.2.2.2.val)
    (inv := fun state : State =>
      let (budget,modes,calls,lower,upper,m) := state
      ∃ k terms, m.val = k+1 ∧ k ≤ band count ∧
        Prefix span count start index initial ⟨budget,modes,calls⟩ baseLow baseHigh lower upper k terms)
    (body := fun state : State =>
      let (budget,modes,calls,lower,upper,m) := state
      integral_loop.body scaleWord count span numerator denominator beginRelative endRelative budget modes calls lower upper m)
    (x := (initial.budget,initial.modes,initial.calls,baseLow,baseHigh,1#usize))
  · rintro ⟨budget,modes,calls,lower,upper,m⟩ ⟨k,terms,mValue,within,prior⟩
    dsimp only at mValue within prior ⊢
    let before : WeightWork := ⟨budget,modes,calls⟩
    have pref : Prefix span count start index initial before baseLow baseHigh lower upper k terms := prior
    by_cases active : m ≤ limit
    · have inBand : m.val ≤ band count := by rw [←limitValue]; exact (UScalar.le_equiv _ _).1 active
      have remainingMode : k < band count := by omega
      have small : m.val ≤ 2^52 := inBand.trans bandCap
      have modesRoom : modes.val + 1 ≤ U64.max := by
        have exactModes := pref.processed.modes
        change modes.val = initial.modes.val + k at exactModes
        omega
      have phasesWithin := phaseModes_mono span (show k + 1 ≤ band count by omega)
      have phasePrefix := phaseModes_next span k
      have enoughFirst : Covers initial.budget (k + phaseModes span k + 1) := by
        intro known trace
        have full := observe known trace
        omega
      have firstRoom : Covers budget 1 := covers_after enoughFirst pref.processed.observed
      obtain ⟨firstResult,middle,first⟩ := debit_returns budget 1#usize firstRoom
      cases firstResult with
      | Err reason =>
        have stopped := first_refused scaleWord numerator denominator lower upper span beginRelative endRelative count m
          modes calls budget middle reason countPositive inBand first
        simp only [stopped,spec_ok]
        exact ⟨k,before,lower,upper,terms,pref,remainingMode,Refused.first _ _ _ first⟩
      | Ok value =>
        cases value
        have firstObservation := observe_again pref.processed.observed first
        have firstCost : middle.remaining.val + 1 = budget.remaining.val := first.remaining
        by_cases skip : wholePeriod span m.val
        · obtain ⟨nextModes,nextM,stepped,modeCounter,mCounter,zero⟩ :=
            WholePeriod.loop_skip scaleWord numerator denominator lower upper span beginRelative endRelative count m
              modes calls budget middle start index geom.countCap inBand denPositive skip first.actual modesRoom
          have phaseZero : phaseMode span (k+1) = 0 := by rw [←mValue,phaseMode,if_pos skip]
          have observed : middle.observations = initial.budget.observations.map
              (List.drop (k+1+phaseModes span (k+1))) := by
            rw [phaseModes_next,phaseZero,add_zero,show k+1+phaseModes span k = k+phaseModes span k+1 by omega]
            exact firstObservation
          have contribution : Contribution (integratedMode count.val (k+1) start (spanValue span) index) 0 0 := by
            refine ⟨by norm_num,by norm_num,?_⟩
            simp [←mValue,spanValue,zero]
          have extended := pref.next (after := ⟨middle,nextModes,calls⟩) (nextLow := lower) (nextHigh := upper) (0,0)
            modeCounter (by simp [before,phaseZero]) (by simpa [before,phaseZero] using firstCost)
            observed (by simp) (by simp) contribution
          have nextValue : nextM.val = k+1+1 := by omega
          have decrease : band count+1-nextM.val < band count+1-m.val := by omega
          simp only [stepped,spec_ok]
          exact ⟨⟨k+1,_,nextValue,by omega,extended⟩,decrease⟩
        · have phaseOne : phaseMode span (k+1) = 1 := by rw [←mValue,phaseMode,if_neg skip]
          have callsRoom : calls.val + 2 ≤ U64.max := by
            have exactCalls := pref.processed.calls
            change calls.val = initial.calls.val + 2 * phaseModes span k at exactCalls
            omega
          have enoughSecond : Covers initial.budget (k + phaseModes span k + 1 + 1) := by
            intro known trace
            have full := observe known trace
            omega
          have secondRoom : Covers middle 1 := covers_after enoughSecond firstObservation
          obtain ⟨secondResult,after,second⟩ := debit_returns middle 2#usize secondRoom
          cases secondResult with
          | Err reason =>
            obtain ⟨nextModes,stopped,modeCounter⟩ := second_refused scaleWord numerator denominator lower upper span
              beginRelative endRelative count m modes calls budget middle after reason countPositive inBand small
              skip modesRoom first second
            have notWhole : ¬wholePeriod span (k+1) := mValue ▸ skip
            simp only [stopped,spec_ok]
            exact ⟨k,before,lower,upper,terms,pref,remainingMode,
              Refused.second _ _ _ _ _ notWhole first second rfl modeCounter rfl⟩
          | Ok value =>
            cases value
            obtain ⟨firstSine,lastSine,begCall,endCall⟩ := geom.sines m
            have upperFits : -(2^48) ≤ baseHigh.val ∧ baseHigh.val ≤ 2^48 := by have := base.upperCap; omega
            obtain ⟨lowCap,highCap⟩ := pref.caps base.lowerCap upperFits (within.trans bandCap)
            obtain ⟨nextModes,nextCalls,nextM,nextLow,nextHigh,lo,hi,stepped,modeCounter,callCounter,
                mCounter,lowerValue,upperValue,contribution⟩ :=
              IntegralMode.loop_add numerator denominator lower upper span beginRelative endRelative count m modes calls
                budget middle after start index (by omega) inBand small skip first second modesRoom callsRoom lowCap highCap
                firstSine lastSine begCall endCall
            have observed : after.observations = initial.budget.observations.map
                (List.drop (k+1+phaseModes span (k+1))) := by
              rw [phaseModes_next,phaseOne,
                show k+1+(phaseModes span k+1) = k+phaseModes span k+1+1 by omega]
              exact observe_again firstObservation second
            have secondCost : after.remaining.val + 2 = middle.remaining.val := second.remaining
            have combined : after.remaining.val + 1 + 2 = budget.remaining.val := by omega
            have extended := pref.next (after := ⟨after,nextModes,nextCalls⟩) (lo,hi)
              modeCounter (by simpa [before,phaseOne] using callCounter) (by simpa [before,phaseOne] using combined)
              observed lowerValue upperValue (by rw [←mValue]; exact contribution)
            have nextValue : nextM.val = k+1+1 := by omega
            have decrease : band count+1-nextM.val < band count+1-m.val := by omega
            simp only [stepped,spec_ok]
            exact ⟨⟨k+1,_,nextValue,by omega,extended⟩,decrease⟩
    · have complete : k = band count := by
        have beyond : band count < m.val := by
          rw [←limitValue]
          exact Nat.lt_of_not_ge (fun h => active ((UScalar.le_equiv _ _).2 h))
        omega
      subst k
      have upperFits : -(2^48) ≤ baseHigh.val ∧ baseHigh.val ≤ 2^48 := by have := base.upperCap; omega
      obtain ⟨lowCap,highCap⟩ := pref.caps base.lowerCap upperFits bandCap
      obtain ⟨lo,hi⟩ := pref.bounds base.lowerOut base.upperOut
      obtain ⟨weight,finished,enclosed⟩ := IntegralBase.total_return span numerator denominator baseLow baseHigh lower upper
        base count start index spanNonneg (by omega) (by omega) lo hi
      have stopped : integral_loop.body scaleWord count span numerator denominator beginRelative endRelative
          budget modes calls lower upper m = ok (done (.Ok weight,budget,modes,calls)) := by
        have mapped := congrArg (fun op : Result PatchWeight3 => do
          let w ← op
          ok (done (core.result.Result.Ok w,budget,modes,calls) : ControlFlow State Returned)) finished
        simp only [IntegralFinish.finish,bind_assoc,bind_tc_ok] at mapped
        simpa only [integral_loop.body,subtract,halve,bind_tc_ok,if_neg active,base.ceilCall] using mapped
      simp only [stopped,spec_ok]
      exact ⟨band count,before,lower,upper,terms,pref,rfl,rfl,enclosed⟩
  · refine ⟨0,fun _ => (0,0),rfl,Nat.zero_le _,⟨⟨by simp,by simp [phaseModes],by simp [phaseModes],?_⟩,?_,?_,by omega⟩⟩
    · cases initial.budget.observations <;> rfl
    · simp [signedPrefix]
    · simp [signedPrefix]

/-- The complete original loop returns the clamped interval and exact visited
    counts, or the first typed refusal with its completed prefix. -/
theorem loop_returns {span : TurnSpan3} {count : Usize} {start : ℝ} {index : Fin count.val}
    {beginRelative endRelative : Ratio} (geom : Geometry span count start index beginRelative endRelative)
    {numerator denominator baseLow baseHigh : I128} (base : Base span numerator denominator baseLow baseHigh)
    (initial : WeightWork) (observe : Covers initial.budget (band count + phaseModes span (band count)))
    (modesFit : initial.modes.val + band count ≤ U64.max) (callsFit : initial.calls.val + 2 * phaseModes span (band count) ≤ U64.max) :
    ∃ returned, integral_loop scaleWord count span initial.budget initial.modes initial.calls numerator denominator
      baseLow baseHigh beginRelative endRelative 1#usize = ok returned ∧ Outcome span count start index initial baseLow baseHigh returned :=
  spec_imp_exists (loop_spec geom base initial observe modesFit callsFit)

end Navier.XPatchIntegralCapture.IntegralLoop

/-- info: 'Navier.XPatchIntegralCapture.IntegralLoop.loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralLoop.loop_returns
