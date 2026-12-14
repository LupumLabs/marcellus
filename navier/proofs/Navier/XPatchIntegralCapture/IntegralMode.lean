import Navier.XPatchIntegralCapture.IntegralControl
import Navier.XPatchIntegralCapture.DirectedDivision

/-! The original non-whole iteration, with the two directed signed products. -/

open Aeneas Aeneas.Std Result ControlFlow WP NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralMode

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (PatchWeight3 integral_loop trig)
open Navier.Grid3.XPatchPressure (angle integratedMode)
open Navier.Grid3.XPatchIntegralWeights (directed_mode_enclosed)
open IntegralControl

set_option autoImplicit false

local notation "Q" => (2 : ℝ) ^ 48
local notation "scaleWord" => 281474976710656#i128

structure SineCall (phase : Ratio) (m : Usize) (target : ℝ) (sine : PatchWeight3) : Prop where
  actual : ∃ rotated cosine, Ratio.mode phase m = ok rotated ∧
    trig rotated = ok (.Ok (Array.make 2#usize [cosine,sine]))
  enclosed : (sine.lower.val : ℝ)/Q ≤ target ∧ target ≤ (sine.upper.val : ℝ)/Q

structure Contribution (target : ℝ) (lower upper : ℤ) : Prop where
  lowerBound : -(2^63) ≤ lower ∧ lower ≤ 2^63
  upperBound : -(2^63) ≤ upper ∧ upper ≤ 2^63
  enclosed : (lower : ℝ)/Q ≤ target ∧ target ≤ (upper : ℝ)/Q

private theorem add_returns (acc term : I128)
    (accCap : -(2^117) ≤ acc.val ∧ acc.val ≤ 2^117)
    (termCap : -(2^63) ≤ term.val ∧ term.val ≤ 2^63) :
    ∃ sum, acc + term = ok sum ∧ sum.val = acc.val + term.val :=
  spec_imp_exists (I128.add_spec (x := acc) (y := term) (by scalar_tac) (by scalar_tac))

/-- A non-whole mode consumes the two exact sine interval outputs and two
    reached debits. It appends both directed ordinates and advances counts. -/
theorem loop_add (numerator denominator lower upper : I128) (span : TurnSpan3)
    (beginRelative endRelative : Ratio) (count m : Usize) (modes calls : U64)
    (before middle after : Stokes3Budget) (start : ℝ) (index : Fin count.val)
    (positive : 0 < m.val) (active : m.val ≤ band count) (small : m.val ≤ 2 ^ 52)
    (nonwhole : ¬wholePeriod span m.val)
    (first : Debit before 1#usize (.Ok ()) middle) (second : Debit middle 2#usize (.Ok ()) after)
    (modesFit : modes.val + 1 ≤ U64.max) (callsFit : calls.val + 2 ≤ U64.max)
    (lowerCap : -(2^117) ≤ lower.val ∧ lower.val ≤ 2^117)
    (upperCap : -(2^117) ≤ upper.val ∧ upper.val ≤ 2^117)
    (firstSine lastSine : PatchWeight3)
    (beginCall : SineCall beginRelative m (Real.sin (angle count.val m.val start index)) firstSine)
    (endCall : SineCall endRelative m
      (Real.sin (angle count.val m.val (start + (span.numerator.val : ℝ)/span.denominator.val) index)) lastSine) :
    ∃ modesNext callsNext : U64, ∃ mNext : Usize, ∃ sumLow sumHigh : I128, ∃ lo hi : ℤ,
      integral_loop.body scaleWord count span numerator denominator beginRelative endRelative
        before modes calls lower upper m = ok (cont (after,modesNext,callsNext,sumLow,sumHigh,mNext)) ∧
      modesNext.val = modes.val + 1 ∧ callsNext.val = calls.val + 2 ∧ mNext.val = m.val + 1 ∧
      sumLow.val = lower.val + lo ∧ sumHigh.val = upper.val + hi ∧
      Contribution (integratedMode count.val m.val start ((span.numerator.val : ℝ)/span.denominator.val) index) lo hi := by
  have countPositive : 0 < count.val := Nat.zero_lt_of_lt index.isLt
  obtain ⟨less,limit,subtract,halve,limitValue⟩ := band_words count countPositive
  have inBand : m ≤ limit := (UScalar.le_equiv _ _).2 (limitValue.symm ▸ active)
  obtain ⟨product,flag,multiplied,tested,meaning⟩ := period_words span m small
  have go : flag = false := Bool.eq_false_iff.mpr (fun eq => nonwhole (meaning.mp eq))
  rw [go] at tested
  obtain ⟨beginMode,firstCosine,begMode,begTrig⟩ := beginCall.actual
  obtain ⟨endMode,lastCosine,endModeCall,endTrig⟩ := endCall.actual
  have begRead : Array.index_usize (Array.make 2#usize [firstCosine,firstSine]) 1#usize = ok firstSine := rfl
  have endRead : Array.index_usize (Array.make 2#usize [lastCosine,lastSine]) 1#usize = ok lastSine := rfl
  obtain ⟨_,loGap,loNum,loDiff,loScale,loValue,loNumLo,loNumHi⟩ :=
    ModeOperands.numerator_returns lastSine.lower firstSine.upper
  obtain ⟨_,hiGap,hiNum,hiDiff,hiScale,hiValue,hiNumLo,hiNumHi⟩ :=
    ModeOperands.numerator_returns lastSine.upper firstSine.lower
  obtain ⟨_,piNext,loDiv,hiDiv,loMul,hiMul,loDivValue,hiDivValue⟩ := ModeOperands.divisor_words_return m small
  have positiveInt : 0 < (m.val : ℤ) := by exact_mod_cast positive
  have loDivBound : 2^49 ≤ loDiv.val := by rw [loDivValue]; omega
  have hiDivBound : 2^49 ≤ hiDiv.val := by rw [hiDivValue]; omega
  obtain ⟨loWord,loCall,loBound⟩ := DirectedDivision.mode_quotient_returns loNum loDiv hiDiv
    false ⟨loNumLo,loNumHi⟩ loDivBound hiDivBound
  obtain ⟨hiWord,hiCall,hiBound⟩ := DirectedDivision.mode_quotient_returns hiNum loDiv hiDiv
    true ⟨hiNumLo,hiNumHi⟩ loDivBound hiDivBound
  have enclosed := directed_mode_enclosed positive start _ index firstSine lastSine
    loNum hiNum loDiv hiDiv loWord hiWord beginCall.enclosed endCall.enclosed
    loValue hiValue loDivValue hiDivValue loCall hiCall
  obtain ⟨sumLo,addLo,sumLoValue⟩ := add_returns lower loWord lowerCap loBound
  obtain ⟨sumHi,addHi,sumHiValue⟩ := add_returns upper hiWord upperCap hiBound
  obtain ⟨modesNext,modesCall,modesValue⟩ := spec_imp_exists
    (U64.add_spec (x := modes) (y := 1#u64) modesFit)
  obtain ⟨callsNext,callsCall,callsValue⟩ := spec_imp_exists
    (U64.add_spec (x := calls) (y := 2#u64) callsFit)
  have nextFit : m.val + 1 ≤ Usize.max := by
    have below : m.val + 1 ≤ count.val := by unfold band at active; omega
    exact below.trans (by scalar_tac)
  obtain ⟨mNext,modeNextCall,modeValue⟩ := spec_imp_exists
    (Usize.add_spec (x := m) (y := 1#usize) nextFit)
  refine ⟨modesNext,callsNext,mNext,sumLo,sumHi,loWord.val,hiWord.val,?_,modesValue,callsValue,
    modeValue,sumLoValue,sumHiValue,loBound,hiBound,enclosed⟩
  simp! only [integral_loop.body, subtract, halve, bind_tc_ok, if_pos inBand, first.actual, second.actual,
    core.result.Result.Insts.CoreOpsTry.branch, modesCall, callsCall, lift,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, multiplied, tested, Bool.false_eq_true, if_false,
    begMode,begTrig,begRead,endModeCall,endTrig,endRead,loDiff,hiDiff,loScale,hiScale,loMul,hiMul,piNext,
    loCall,hiCall,addLo,addHi,modeNextCall]

end Navier.XPatchIntegralCapture.IntegralMode

/-- info: 'Navier.XPatchIntegralCapture.IntegralMode.loop_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralMode.loop_add
