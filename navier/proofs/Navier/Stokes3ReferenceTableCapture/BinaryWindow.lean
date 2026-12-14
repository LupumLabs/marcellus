import Navier.Stokes3ReferenceTableCapture.Funs
import Navier.Stokes3ReferenceTableCapture.Packing
import Navier.Stokes3ReferenceTableCapture.Math
import Navier.Stokes3ReferenceTableCapture.WindowMath
import Navier.Stokes3ViscosityProducerCapture.LimbBits
import Navier.Stokes3ViscosityProducerCapture.LimbDivide
import Navier.Stokes3ViscosityProducerCapture.LimbShiftLeft
import Navier.Stokes3ViscosityProducerCapture.RegisterBasics

/-! Successful binary windows retain the complete quotient and a conservative fractional remainder. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture

namespace Navier.Stokes3ReferenceTableCapture.BinaryWindow

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Internal

abbrev Payload := core.result.Result (Bool×U128×I64×Bool) arithmetic.Capacity

def packed (negative : Bool) (quotient product original : Words) (shift : I64) :
    Result (core.result.Result (Bool×U128×I64×Bool) arithmetic.Capacity) := do
  let sticky ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 product original
  let q ← Packing.low128 quotient
  let exponent ← -.shift
  ok (.Ok (negative,q,exponent,sticky))

def propagate (negative : Bool) (quotient original : Words) (shift : I64)
    (result : core.result.Result Words arithmetic.Capacity) :
    Result (core.result.Result (Bool×U128×I64×Bool) arithmetic.Capacity) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue product => packed negative quotient product original shift
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Bool×U128×I64×Bool) (core.convert.FromSame arithmetic.Capacity) residual

def finish (negative : Bool) (quotient divisor original : Words) (shift : I64) :
    Result (core.result.Result (Bool×U128×I64×Bool) arithmetic.Capacity) := do
  let result ← arithmetic.multiply quotient divisor
  propagate negative quotient original shift result

theorem finish_successful (negative : Bool) (quotient divisor original : Words) (shift : I64)
    (outNegative : Bool) (q : U128) (e : I64) (sticky : Bool)
    (positive : 0<wordsValue divisor) (small : wordsValue quotient<2^128)
    (divisionCall : arithmetic.divide original divisor=ok quotient)
    (called : finish negative quotient divisor original shift=ok (.Ok (outNegative,q,e,sticky))) :
    outNegative=negative ∧ e.val=-shift.val ∧ ∃ f : ℚ, Math.Remainder sticky f ∧
      (q.val:ℚ)+f=(wordsValue original:ℚ)/wordsValue divisor := by
  have quotientValue := divide_successful original divisor quotient positive divisionCall
  unfold finish at called
  obtain ⟨result,multiplyCall,called⟩ := bind_successful (arithmetic.multiply quotient divisor)
    (propagate negative quotient original shift) (.Ok (outNegative,q,e,sticky)) called
  cases result with
  | Err error =>
    simp only [propagate,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    cases called
  | Ok product =>
    have productValue := multiply_successful quotient divisor product multiplyCall
    change packed negative quotient product original shift=ok (.Ok (outNegative,q,e,sticky)) at called
    unfold packed at called
    obtain ⟨actualSticky,stickyCall,called⟩ := bind_successful
      (core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 product original)
      (fun actualSticky => do
        let packedQ ← Packing.low128 quotient
        let exponent ← -.shift
        ok (.Ok (negative,packedQ,exponent,actualSticky) : Payload)) (.Ok (outNegative,q,e,sticky) : Payload) called
    obtain ⟨packedQ,packedCall,called⟩ := bind_successful (Packing.low128 quotient)
      (fun packedQ => do
        let exponent ← -.shift
        ok (.Ok (negative,packedQ,exponent,actualSticky) : Payload)) (.Ok (outNegative,q,e,sticky) : Payload) called
    have packedValue := Packing.low128_successful quotient packedQ small packedCall
    obtain ⟨exponent,negateCall,called⟩ := bind_successful (-.shift)
      (fun exponent => ok (.Ok (negative,packedQ,exponent,actualSticky) : Payload))
      (.Ok (outNegative,q,e,sticky) : Payload) called
    have exponentValue := IScalar.tryMk_eq .I64 (-shift.val)
    change IScalar.tryMk .I64 (-shift.val)=ok exponent at negateCall
    rw [negateCall] at exponentValue
    have same := core.result.Result.Ok.inj (Result.ok.inj called)
    have negativeSame : negative=outNegative := congrArg Prod.fst same
    have qSame : packedQ=q := congrArg (fun p : Bool×U128×I64×Bool => p.2.1) same
    have eSame : exponent=e := congrArg (fun p : Bool×U128×I64×Bool => p.2.2.1) same
    have stickySame : actualSticky=sticky := congrArg (fun p : Bool×U128×I64×Bool => p.2.2.2) same
    have clear : actualSticky=false → wordsValue original/wordsValue divisor*wordsValue divisor=wordsValue original := by
      intro cleared
      have arrays : product=original := Packing.unequal_false product original (by simpa only [cleared] using stickyCall)
      rw [←quotientValue,←productValue,arrays]
    obtain ⟨remainder,recombined⟩ := Math.quotient_remainder (wordsValue original) (wordsValue divisor)
      actualSticky positive clear
    let f : ℚ := (((wordsValue original%wordsValue divisor:Nat):ℚ)/(wordsValue divisor:ℚ))
    refine ⟨negativeSame.symm,(congrArg IScalar.val eSame).symm.trans exponentValue.1,f,?_,?_⟩
    · rw [←stickySame]
      exact remainder
    · rw [←qSame,packedValue,quotientValue]
      exact recombined

def divided (negative : Bool) (original divisor : Words) (shift : I64) : Result Payload := do
  let quotient ← arithmetic.divide original divisor
  finish negative quotient divisor original shift

theorem divided_successful (negative : Bool) (original divisor : Words) (shift : I64)
    (outNegative : Bool) (q : U128) (e : I64) (sticky : Bool)
    (positive : 0<wordsValue divisor) (small : wordsValue original/wordsValue divisor<2^121)
    (called : divided negative original divisor shift=ok (.Ok (outNegative,q,e,sticky))) :
    outNegative=negative ∧ e.val=-shift.val ∧ ∃ f : ℚ, Math.Remainder sticky f ∧
      (q.val:ℚ)+f=(wordsValue original:ℚ)/wordsValue divisor := by
  unfold divided at called
  obtain ⟨quotient,divisionCall,called⟩ := bind_successful (arithmetic.divide original divisor)
    (fun quotient => finish negative quotient divisor original shift) (.Ok (outNegative,q,e,sticky) : Payload) called
  have value := divide_successful original divisor quotient positive divisionCall
  have bounded : wordsValue quotient<2^128 := by rw [value];exact small.trans (by decide)
  exact finish_successful negative quotient divisor original shift outNegative q e sticky positive bounded divisionCall called

def numerator_result (negative : Bool) (divisor : Words) (shift : I64)
    (result : core.result.Result Words arithmetic.Capacity) : Result Payload := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue original => divided negative original divisor shift
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Bool×U128×I64×Bool) (core.convert.FromSame arithmetic.Capacity) residual

def denominator_result (negative : Bool) (original : Words) (shift : I64)
    (result : core.result.Result Words arithmetic.Capacity) : Result Payload := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue divisor => divided negative original divisor shift
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Bool×U128×I64×Bool) (core.convert.FromSame arithmetic.Capacity) residual

def scaled (negative : Bool) (n d : Words) (shift : I64) : Result Payload := do
  if shift>=0#i64 then
    let amount := IScalar.hcast .U32 shift
    let result ← arithmetic.shift_left n amount
    numerator_result negative d shift result
  else
    let magnitude ← core.num.I64.unsigned_abs shift
    let amount := UScalar.cast .U32 magnitude
    let result ← arithmetic.shift_left d amount
    denominator_result negative n shift result

theorem scaled_successful (negative : Bool) (n d : Words) (shift : I64) (bn bd : Nat)
    (outNegative : Bool) (q : U128) (e : I64) (sticky : Bool)
    (positive : 0<wordsValue d) (countPositive : 0<bd) (bnBound : bn≤10240) (bdBound : bd≤10240)
    (upper : wordsValue n<2^bn) (lower : 2^(bd-1)≤wordsValue d)
    (offset : shift.val=120+(bd:Int)-(bn:Int))
    (called : scaled negative n d shift=ok (.Ok (outNegative,q,e,sticky))) :
    outNegative=negative ∧ ∃ f : ℚ, Math.Remainder sticky f ∧
      ((q.val:ℚ)+f)*(2:ℚ)^e.val=(wordsValue n:ℚ)/wordsValue d := by
  unfold scaled at called
  by_cases sign : shift>=0#i64
  · rw [if_pos sign] at called
    have nonnegative : 0≤shift.val := (IScalar.le_equiv _ _).mp sign
    have bounded : shift.val≤10360 := by omega
    let amount : U32 := IScalar.hcast .U32 shift
    have castMeaning := IScalar.hcast_inBounds_spec .U32 shift (by scalar_tac)
    change (amount.val:Int)=shift.val at castMeaning
    have count : bn+amount.val=120+bd := by omega
    change (do
      let result ← arithmetic.shift_left n amount
      numerator_result negative d shift result)=ok (.Ok (outNegative,q,e,sticky)) at called
    obtain ⟨result,shiftCall,called⟩ := bind_successful (arithmetic.shift_left n amount)
      (numerator_result negative d shift) (.Ok (outNegative,q,e,sticky) : Payload) called
    cases result with
    | Err error =>
      simp only [numerator_result,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      cases called
    | Ok shifted =>
      have shiftedValue := shift_left_successful n shifted amount shiftCall
      change divided negative shifted d shift=ok (.Ok (outNegative,q,e,sticky)) at called
      have small : wordsValue shifted/wordsValue d<2^121 := by
        rw [shiftedValue]
        exact Math.quotient_scaled_small (wordsValue n) (wordsValue d) bn bd amount.val positive countPositive upper lower count
      obtain ⟨same,eValue,f,fraction,ratio⟩ := divided_successful negative shifted d shift outNegative q e sticky positive small called
      have exponent : e.val=-(amount.val:Int) := by rw [eValue,castMeaning]
      have ratioScaled := WindowMath.numerator_scaled (wordsValue n) (wordsValue d) amount.val
        ((q.val:ℚ)+f) (by simpa only [shiftedValue] using ratio)
      exact ⟨same,f,fraction,by simpa only [exponent] using ratioScaled⟩
  · rw [if_neg sign] at called
    have negativeShift : shift.val<0 := by
      exact Int.lt_of_not_ge (fun h => sign ((IScalar.le_equiv _ _).mpr h))
    obtain ⟨magnitude,absCall,called⟩ := bind_successful (core.num.I64.unsigned_abs shift)
      (fun magnitude => do
        let result ← arithmetic.shift_left d (UScalar.cast .U32 magnitude)
        denominator_result negative n shift result) (.Ok (outNegative,q,e,sticky) : Payload) called
    have absMeaning := Navier.Stokes3FrameInitCapture.Scalar.unsigned_abs64_spec shift
    have magnitudeValue : magnitude.val=shift.val.natAbs := by simpa only [absCall,spec_ok] using absMeaning
    have magnitudeInt : (magnitude.val:Int)=-shift.val := by rw [magnitudeValue,Int.natCast_natAbs,abs_of_neg negativeShift]
    have smallMagnitude : magnitude.val<2^32 := by omega
    let amount : U32 := UScalar.cast .U32 magnitude
    have amountValue : amount.val=magnitude.val := by
      have formula : amount.val=magnitude.val%2^32 := UScalar.cast_val_eq .U32 magnitude
      exact formula.trans (Nat.mod_eq_of_lt smallMagnitude)
    have negativeAmount : shift.val=-(amount.val:Int) := by omega
    have count : 120+bd+amount.val=bn := by omega
    change (do
      let result ← arithmetic.shift_left d amount
      denominator_result negative n shift result)=ok (.Ok (outNegative,q,e,sticky)) at called
    obtain ⟨result,shiftCall,called⟩ := bind_successful (arithmetic.shift_left d amount)
      (denominator_result negative n shift) (.Ok (outNegative,q,e,sticky) : Payload) called
    cases result with
    | Err error =>
      simp only [denominator_result,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      cases called
    | Ok shifted =>
      have shiftedValue := shift_left_successful d shifted amount shiftCall
      have shiftedPositive : 0<wordsValue shifted := by rw [shiftedValue];positivity
      change divided negative n shifted shift=ok (.Ok (outNegative,q,e,sticky)) at called
      have small : wordsValue n/wordsValue shifted<2^121 := by
        rw [shiftedValue]
        exact Math.quotient_divisor_scaled_small (wordsValue n) (wordsValue d) bn bd amount.val positive countPositive upper lower count
      obtain ⟨same,eValue,f,fraction,ratio⟩ := divided_successful negative n shifted shift outNegative q e sticky shiftedPositive small called
      have exponent : e.val=(amount.val:Int) := by rw [eValue,negativeAmount];omega
      have ratioScaled := WindowMath.denominator_scaled (wordsValue n) (wordsValue d) amount.val
        ((q.val:ℚ)+f) (by simpa only [shiftedValue] using ratio)
      exact ⟨same,f,fraction,by simpa only [exponent] using ratioScaled⟩

def nonzero (r : Rational) : Result Payload := do
  let width ← I64.Insts.CoreConvertFromU32.from dyadic.DYADIC_BITS
  let db ← arithmetic.bits r.denominator.limbs
  let db64 ← I64.Insts.CoreConvertFromU32.from db
  let sum ← width+db64
  let nb ← arithmetic.bits r.numerator.limbs
  let nb64 ← I64.Insts.CoreConvertFromU32.from nb
  let shift ← sum-nb64
  scaled r.negative r.numerator.limbs r.denominator.limbs shift

def run (r : Rational) : Result Payload := do
  let zero ← arithmetic.CertificateRational.is_zero r
  if zero then ok (.Ok (false,0#u128,0#i64,false)) else nonzero r

theorem source_equation (r : Rational) :
    arithmetic.CertificateRational.binary_window r dyadic.DYADIC_BITS=run r := by
  unfold arithmetic.CertificateRational.binary_window run nonzero scaled numerator_result denominator_result
    divided finish propagate packed Packing.low128
  simp only [arithmetic.CertificateRational.num,arithmetic.CertificateRational.den,
    reference.Register.impl.limbs,reference.NonZeroRegister.register,bind_tc_ok,bind_assoc_eq,lift]
  rfl

theorem nonzero_successful (r : Rational) (outNegative : Bool) (q : U128) (e : I64) (sticky : Bool)
    (valid : Valid r) (called : nonzero r=ok (.Ok (outNegative,q,e,sticky))) :
    ∃ f : ℚ, Math.Remainder sticky f ∧
      Math.signed outNegative ((q.val:ℚ)+f)*(2:ℚ)^e.val=rationalValue r := by
  obtain ⟨width,widthCall,widthValue⟩ := Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns dyadic.DYADIC_BITS
  obtain ⟨db,dbCall,dbBound,_,denBounds⟩ := spec_imp_exists (bits_bounds_spec r.denominator.limbs)
  obtain ⟨dbPositive,denLower⟩ := denBounds (Nat.ne_of_gt valid)
  obtain ⟨db64,dbCast,dbValue⟩ := Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns db
  obtain ⟨nb,nbCall,nbBound,numUpper,_⟩ := spec_imp_exists (bits_bounds_spec r.numerator.limbs)
  obtain ⟨nb64,nbCast,nbValue⟩ := Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns nb
  unfold nonzero at called
  rw [widthCall,bind_tc_ok,dbCall,bind_tc_ok,dbCast,bind_tc_ok] at called
  obtain ⟨sum,sumCall,called⟩ := bind_successful (width+db64)
    (fun sum => do
      let count ← arithmetic.bits r.numerator.limbs
      let count64 ← I64.Insts.CoreConvertFromU32.from count
      let shift ← sum-count64
      scaled r.negative r.numerator.limbs r.denominator.limbs shift) (.Ok (outNegative,q,e,sticky) : Payload) called
  have sumMeaning := IScalar.tryMk_eq .I64 (width.val+db64.val)
  change IScalar.tryMk .I64 (width.val+db64.val)=ok sum at sumCall
  rw [sumCall] at sumMeaning
  rw [nbCall,bind_tc_ok,nbCast,bind_tc_ok] at called
  obtain ⟨shift,shiftCall,called⟩ := bind_successful (sum-nb64)
    (scaled r.negative r.numerator.limbs r.denominator.limbs) (.Ok (outNegative,q,e,sticky) : Payload) called
  have shiftMeaning := IScalar.tryMk_eq .I64 (sum.val-nb64.val)
  change IScalar.tryMk .I64 (sum.val-nb64.val)=ok shift at shiftCall
  rw [shiftCall] at shiftMeaning
  have bitValue : dyadic.DYADIC_BITS.val=120 := by rw [dyadic.DYADIC_BITS.eq_def];rfl
  have offset : shift.val=120+(db.val:Int)-(nb.val:Int) := by
    rw [shiftMeaning.1,sumMeaning.1,widthValue,dbValue,nbValue,bitValue]
    norm_num
  obtain ⟨same,f,fraction,value⟩ := scaled_successful r.negative r.numerator.limbs r.denominator.limbs shift
    nb.val db.val outNegative q e sticky valid dbPositive nbBound dbBound numUpper denLower offset called
  refine ⟨f,fraction,?_⟩
  rw [same]
  have signedValue := WindowMath.signed_scale r.negative ((q.val:ℚ)+f)
    ((numerator r:ℚ)/denominator r) ((2:ℚ)^e.val) 1 (by simpa only [mul_one,numerator,denominator] using value)
  cases sign : r.negative <;>
    simpa [rationalValue,Math.signed,sign,neg_div] using signedValue

end Internal

/-- A successful 120-bit source window encloses the original signed rational before outward rounding. -/
theorem successful (r : Rational) (negative : Bool) (q : U128) (e : I64) (sticky : Bool)
    (valid : Valid r)
    (called : arithmetic.CertificateRational.binary_window r dyadic.DYADIC_BITS=ok (.Ok (negative,q,e,sticky))) :
    ∃ f : ℚ, Math.Remainder sticky f ∧
      Math.signed negative ((q.val:ℚ)+f)*(2:ℚ)^e.val=rationalValue r := by
  rw [Internal.source_equation] at called
  unfold Internal.run at called
  obtain ⟨zero,zeroCall,called⟩ := bind_successful (arithmetic.CertificateRational.is_zero r)
    (fun zero => if zero then ok (.Ok (false,0#u128,0#i64,false)) else Internal.nonzero r)
    (.Ok (negative,q,e,sticky) : Internal.Payload) called
  have zeroSpec := rational_is_zero_spec r
  have zeroValue : zero=decide (numerator r=0) := by simpa only [zeroCall,spec_ok] using zeroSpec
  cases zero with
  | false =>
    change Internal.nonzero r=ok (.Ok (negative,q,e,sticky)) at called
    exact Internal.nonzero_successful r negative q e sticky valid called
  | true =>
    change ok (.Ok (false,0#u128,0#i64,false) : Internal.Payload)=
      ok (.Ok (negative,q,e,sticky) : Internal.Payload) at called
    cases called
    have noNumerator : numerator r=0 := of_decide_eq_true zeroValue.symm
    refine ⟨0,⟨by norm_num,by norm_num,by intro;rfl⟩,?_⟩
    norm_num [rationalValue,noNumerator,Math.signed]

end Navier.Stokes3ReferenceTableCapture.BinaryWindow
