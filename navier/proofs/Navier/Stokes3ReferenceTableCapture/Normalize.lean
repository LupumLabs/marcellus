import Navier.Stokes3ReferenceTableCapture.Funs
import Navier.Stokes3ReferenceTableCapture.Bits
import Navier.Stokes3ReferenceTableCapture.Math
import Navier.Stokes3FrameInitCapture.FixedEnclosure

/-! The actual normalization tail preserves the signed dyadic value. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.Normalize

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev value := Navier.Stokes3FrameInitCapture.FixedEnclosure.dyadicValue

def tail (negative : Bool) (magnitude : U128) (exponent : I64) :
    Result (core.result.Result dyadic.Dyadic CertificateRefusal) := do
  let zeros ← lift (core.num.U128.leading_zeros magnitude)
  let length ← 128#u32 - zeros
  let shift ← dyadic.DYADIC_BITS - length
  let normalized ← magnitude <<< shift
  let shift64 ← I64.Insts.CoreConvertFromU32.from shift
  let packed ← exponent - shift64
  let converted ← I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from packed
  let mapped ← core.result.Result.map_err
    dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal converted ()
  let flow ← core.result.Result.Insts.CoreOpsTry.branch mapped
  match flow with
  | .Continue exp =>
    let mantissa ← lift (UScalar.hcast .I128 normalized)
    if negative then
      let signed ← -.mantissa
      ok (.Ok ⟨signed,exp⟩)
    else ok (.Ok ⟨mantissa,exp⟩)
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dyadic.Dyadic (core.convert.FromSame CertificateRefusal) residual

theorem tail_successful (negative : Bool) (magnitude : U128) (exponent : I64) (out : dyadic.Dyadic)
    (nonzero : 0<magnitude.val) (small : magnitude.val<2^120)
    (called : tail negative magnitude exponent=ok (.Ok out)) :
    value out=Math.signed negative (magnitude.val:ℚ)*(2:ℚ)^exponent.val := by
  obtain ⟨count,countCall,countValue⟩ := Bits.leading_count_returns magnitude
  have lengthBound : count.val≤120 := by rw [countValue]; exact Bits.bounded_length _ _ small
  have countPositive : 0<count.val := by
    rw [countValue,Bits.length,if_neg (by omega : magnitude.val≠0)]
    omega
  obtain ⟨shift,shiftCall,shiftValue⟩ := spec_imp_exists (U32.sub_spec
    (x:=120#u32) (y:=count) (by scalar_tac))
  have shiftExact : shift.val=120-count.val := shiftValue.1
  have shiftBound : shift.val<128 := by omega
  obtain ⟨normalized,normalizeCall,normalizeValue,_⟩ := spec_imp_exists
    (U128.ShiftLeft_spec magnitude shift (by simpa using shiftBound))
  have upper : magnitude.val<2^count.val := by rw [countValue]; exact Bits.upper _
  have fits : magnitude.val*2^shift.val<2^120 := by
    have multiple := Nat.mul_lt_mul_of_pos_right upper (by positivity : 0<2^shift.val)
    rw [←pow_add,show count.val+shift.val=120 by omega] at multiple
    exact multiple
  have exactWord : normalized.val=magnitude.val*2^shift.val := by
    have formula : normalized.val=(magnitude.val*2^shift.val) % 2^128 := by
      simpa [Nat.shiftLeft_eq,U128.size,U128.numBits] using normalizeValue
    exact formula.trans (Nat.mod_eq_of_lt (fits.trans (by decide)))
  obtain ⟨shift64,castCall,castValue⟩ := Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns shift
  unfold tail at called
  simp only [lift,bind_tc_ok,countCall,dyadic.DYADIC_BITS,shiftCall,normalizeCall,castCall] at called
  obtain ⟨packed,subtractCall,called⟩ := bind_successful _ _ _ called
  have subtractMeaning := IScalar.tryMk_eq .I64 (exponent.val-shift64.val)
  change IScalar.tryMk .I64 (exponent.val-shift64.val)=ok packed at subtractCall
  rw [subtractCall] at subtractMeaning
  have exponentValue : packed.val=exponent.val-(shift.val:Int) := by rw [subtractMeaning.1,castValue]
  obtain ⟨converted,conversionCall,called⟩ := bind_successful _ _ _ called
  cases converted with
  | Err error =>
      simp only [core.result.Result.map_err,
        dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      cases called
  | Ok exp =>
    have expValue := Scalar.try_i32_successful packed exp conversionCall
    have castMeaning := UScalar.hcast_inBounds_spec .I128 normalized (by
      have cap : normalized.val < 2^120 := by rw [exactWord]; exact fits
      rw [IScalar.max_IScalarTy_I128_eq,I128.max_eq]
      norm_num at cap
      omega)
    change (UScalar.hcast .I128 normalized).val=(normalized.val:Int) at castMeaning
    have dyadicValue : (normalized.val:ℚ)*(2:ℚ)^exp.val=(magnitude.val:ℚ)*(2:ℚ)^exponent.val := by
      rw [expValue,exponentValue,exactWord]
      exact Math.normalize_value magnitude.val shift.val exponent.val
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at called
    cases negative with
    | false =>
      cases called
      simpa only [value,Navier.Stokes3FrameInitCapture.FixedEnclosure.dyadicValue,castMeaning,Int.cast_natCast,Math.signed,Bool.false_eq_true,reduceIte] using dyadicValue
    | true =>
      simp only [reduceIte] at called
      obtain ⟨signed,negCall,called⟩ := bind_successful _ _ _ called
      have negativeValue := IScalar.tryMk_eq .I128 (-(UScalar.hcast .I128 normalized).val)
      change IScalar.tryMk .I128 (-(UScalar.hcast .I128 normalized).val)=ok signed at negCall
      rw [negCall] at negativeValue
      cases called
      simp only [value,Navier.Stokes3FrameInitCapture.FixedEnclosure.dyadicValue,negativeValue.1,castMeaning,Int.cast_neg,Int.cast_natCast,Math.signed,reduceIte,neg_mul]
      exact congrArg Neg.neg dyadicValue

end Navier.Stokes3ReferenceTableCapture.Normalize
