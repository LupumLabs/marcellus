import Navier.Stokes3SignedNormalCapture.Rational
import Navier.XPatchPressureScanCapture.RealIntervals

/-! The return helper scales the original signed interval by the original
surface area. Its negative branch exchanges and negates the endpoint words. -/

namespace Navier.Stokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open NavierStokes3SignedNormalCapture (Calls)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.arithmetic (CertificateRational)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.surface (SharpSurface3)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal
  (finish_signed_normal)
open NavierXPatchReductionSource.cartesian.stokes3.stress.patch (PatchOrientation3)
open NavierStokes3NormalJudgmentCapture.Meaning (ValidRational value)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints Contains)
open NavierStokes3DyadicShiftCapture (NormalizedWord negate_enclosure_spec)
open Navier.XPatchPressureScanCapture (RepresentsReal contains_cast multiply_real)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

noncomputable section

private abbrev dyadicValue := NavierStokes3DyadicShiftCapture.value

abbrev Bounds := Array CertificateRational 2#usize

def boundAt (words : Bounds) (slot : Fin 2) : CertificateRational :=
  readAt words ⟨slot.val, slot.isLt⟩

/-- Exact and directed semantics of the two remaining wide conversions.
Capacity refusal and all outer failures stay visible at either call. -/
structure ConversionLaws [p : Calls] : Prop where
  fromRational (source : CertificateRational) (out : Enclosure) :
    ValidRational source → p.fromRational source = ok (.Ok out) →
      NormalizedEndpoints out ∧ Contains out (value source)
  toRational (source : dyadic.Dyadic) (out : CertificateRational) :
    p.toRational source = ok (.Ok out) →
      ValidRational out ∧ value out = dyadicValue source

/-- The scale call is its real conversion followed by the proved directed
product. The signed interval is multiplied before orientation is applied. -/
theorem scale_successful [p : Calls] (laws : ConversionLaws) {input out : Enclosure} {x : ℝ}
    (represented : RepresentsReal input x) (factor : CertificateRational)
    (valid : ValidRational factor) (actual : Enclosure.scale input factor = ok (.Ok out)) :
    RepresentsReal out (x * (value factor : ℝ)) := by
  unfold Enclosure.scale at actual
  obtain ⟨status, converted, product⟩ := bind_success (p.fromRational factor) _ _ actual
  cases status with
  | Err refusal => cases product
  | Ok interval =>
    obtain ⟨normal, contained⟩ := laws.fromRational factor interval valid converted
    exact multiply_real represented ⟨normal, contains_cast contained⟩ product

def orient (orientation : PatchOrientation3) (scaled : Enclosure) : Result Enclosure :=
  match orientation with
  | .Positive => ok scaled
  | .Negative => Enclosure.negate scaled

def orientedValue (orientation : PatchOrientation3) (x : ℝ) : ℝ :=
  match orientation with
  | .Positive => x
  | .Negative => -x

def orientedLower (orientation : PatchOrientation3) (scaled : Enclosure) : ℚ :=
  match orientation with
  | .Positive => dyadicValue scaled.lo
  | .Negative => -dyadicValue scaled.hi

def orientedUpper (orientation : PatchOrientation3) (scaled : Enclosure) : ℚ :=
  match orientation with
  | .Positive => dyadicValue scaled.hi
  | .Negative => -dyadicValue scaled.lo

private theorem safe_mantissa (word : dyadic.Dyadic)
    (normal : NormalizedWord word.mantissa word.exponent) :
    word.mantissa ≠ IScalar.min .I128 := by
  intro atMin
  have same : word.mantissa.val = I128.min := atMin.trans IScalar.min_IScalarTy_I128_eq
  rw [I128.min_eq] at same
  simp [NormalizedWord, same] at normal

private theorem orient_values (orientation : PatchOrientation3) (scaled out : Enclosure)
    (normal : NormalizedEndpoints scaled) (called : orient orientation scaled = ok out) :
    dyadicValue out.lo = orientedLower orientation scaled ∧
      dyadicValue out.hi = orientedUpper orientation scaled := by
  cases orientation with
  | Positive =>
    have same : scaled = out := Result.ok.inj called
    subst out
    exact ⟨rfl, rfl⟩
  | Negative =>
    obtain ⟨negated, negatedCall, lo, hi⟩ := negate_enclosure_spec scaled
      (safe_mantissa _ normal.1) (safe_mantissa _ normal.2)
    change Enclosure.negate scaled = ok negated at negatedCall
    change Enclosure.negate scaled = ok out at called
    have same : negated = out := Result.ok.inj (negatedCall.symm.trans called)
    exact ⟨same ▸ lo, same ▸ hi⟩

private theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl

/-- The successful returned array identifies the exact area, scaled interval,
orientation, and both rational conversions of the selected endpoints. -/
theorem finish_selected_calls [Calls] (sum : Enclosure) (surface : SharpSurface3)
    (out : Bounds) (actual : finish_signed_normal sum surface = ok (.Ok out)) :
    ∃ (area : CertificateRational) (scaled : Enclosure) (orientation : PatchOrientation3)
      (oriented : Enclosure) (lo hi : CertificateRational),
      SharpSurface3.area surface = ok area ∧
      Enclosure.scale sum area = ok (.Ok scaled) ∧
      SharpSurface3.orientation surface = ok orientation ∧
      orient orientation scaled = ok oriented ∧
      dyadic.Dyadic.to_rational oriented.lo = ok (.Ok lo) ∧
      dyadic.Dyadic.to_rational oriented.hi = ok (.Ok hi) ∧
      out = Array.make 2#usize [lo, hi] := by
  unfold finish_signed_normal at actual
  obtain ⟨area, areaCall, tail⟩ := bind_success (SharpSurface3.area surface) _ _ actual
  obtain ⟨status, scaleCall, tail⟩ := bind_success (Enclosure.scale sum area) _ _ tail
  cases status with
  | Err refusal => cases tail
  | Ok scaled =>
    simp only [branch_ok, bind_tc_ok] at tail
    obtain ⟨orientation, orientationCall, tail⟩ :=
      bind_success (SharpSurface3.orientation surface) _ _ tail
    obtain ⟨oriented, orientedCall, tail⟩ := bind_success (orient orientation scaled) _ _ tail
    simp only [Enclosure.lower, bind_tc_ok] at tail
    obtain ⟨status, loCall, tail⟩ := bind_success (dyadic.Dyadic.to_rational oriented.lo) _ _ tail
    cases status with
    | Err refusal => cases tail
    | Ok lo =>
      simp only [branch_ok, bind_tc_ok, Enclosure.upper] at tail
      obtain ⟨status, hiCall, tail⟩ := bind_success (dyadic.Dyadic.to_rational oriented.hi) _ _ tail
      cases status with
      | Err refusal => cases tail
      | Ok hi =>
        simp only [branch_ok, bind_tc_ok] at tail
        have slots : Array.make 2#usize [lo, hi] = out :=
          core.result.Result.Ok.inj (Result.ok.inj tail)
        exact ⟨area, scaled, orientation, oriented, lo, hi, areaCall, scaleCall, orientationCall,
          orientedCall, loCall, hiCall, slots.symm⟩

structure Finished [Calls] (sum : Enclosure) (x : ℝ) (area : CertificateRational)
    (orientation : PatchOrientation3) (out : Bounds) : Prop where
  lowValid : ValidRational (boundAt out 0)
  highValid : ValidRational (boundAt out 1)
  encloses :
    (value (boundAt out 0) : ℝ) ≤ orientedValue orientation (x * (value area : ℝ)) ∧
      orientedValue orientation (x * (value area : ℝ)) ≤ (value (boundAt out 1) : ℝ)
  endpointCalls : ∃ scaled,
    Enclosure.scale sum area = ok (.Ok scaled) ∧
    value (boundAt out 0) = orientedLower orientation scaled ∧
    value (boundAt out 1) = orientedUpper orientation scaled

/-- The actual directed return brackets the signed real traction represented
by the input and uses the area and orientation from the same surface. -/
theorem finish_successful [Calls] (laws : ConversionLaws) (sum : Enclosure) (x : ℝ)
    (represented : RepresentsReal sum x) (surface : SharpSurface3)
    (area : CertificateRational) (valid : ValidRational area) (orientation : PatchOrientation3)
    (areaRead : SharpSurface3.area surface = ok area)
    (orientationRead : SharpSurface3.orientation surface = ok orientation)
    (out : Bounds) (actual : finish_signed_normal sum surface = ok (.Ok out)) :
    Finished sum x area orientation out := by
  obtain ⟨selectedArea, scaled, selectedOrientation, oriented, lo, hi, areaCall, scaleCall,
    orientationCall, orientedCall, loCall, hiCall, slots⟩ := finish_selected_calls sum surface out actual
  have sameArea : selectedArea = area := Result.ok.inj (areaCall.symm.trans areaRead)
  have sameOrientation : selectedOrientation = orientation :=
    Result.ok.inj (orientationCall.symm.trans orientationRead)
  subst selectedArea selectedOrientation
  have product := scale_successful laws represented area valid scaleCall
  obtain ⟨lower, upper⟩ := orient_values orientation scaled oriented product.1 orientedCall
  obtain ⟨loValid, loValue⟩ := laws.toRational oriented.lo lo loCall
  obtain ⟨hiValid, hiValue⟩ := laws.toRational oriented.hi hi hiCall
  have loSlot : boundAt out 0 = lo := by rw [slots]; rfl
  have hiSlot : boundAt out 1 = hi := by rw [slots]; rfl
  have loExact := loValue.trans lower
  have hiExact := hiValue.trans upper
  refine ⟨loSlot.symm ▸ loValid, hiSlot.symm ▸ hiValid, ?_,
    ⟨scaled, scaleCall, loSlot.symm ▸ loExact, hiSlot.symm ▸ hiExact⟩⟩
  rw [loSlot, hiSlot, loExact, hiExact]
  cases orientation with
  | Positive => exact product.2
  | Negative =>
    simpa [orientedLower, orientedUpper, orientedValue] using
      And.intro (neg_le_neg product.2.2) (neg_le_neg product.2.1)

/-- A successful reversal of the very same scaled surface integral returns
the negated upper word as its lower endpoint and conversely, in decoded units. -/
theorem finish_reversal [Calls] (laws : ConversionLaws) (sum : Enclosure) (x : ℝ)
    (represented : RepresentsReal sum x) (positive negative : SharpSurface3)
    (area : CertificateRational) (valid : ValidRational area)
    (positiveArea : SharpSurface3.area positive = ok area)
    (negativeArea : SharpSurface3.area negative = ok area)
    (positiveOrientation : SharpSurface3.orientation positive = ok .Positive)
    (negativeOrientation : SharpSurface3.orientation negative = ok .Negative)
    (forward backward : Bounds)
    (first : finish_signed_normal sum positive = ok (.Ok forward))
    (second : finish_signed_normal sum negative = ok (.Ok backward)) :
    value (boundAt backward 0) = -value (boundAt forward 1) ∧
      value (boundAt backward 1) = -value (boundAt forward 0) := by
  obtain ⟨direct, directCall, directLo, directHi⟩ :=
    (finish_successful laws sum x represented positive area valid .Positive positiveArea
      positiveOrientation forward first).endpointCalls
  obtain ⟨reversed, reversedCall, reversedLo, reversedHi⟩ :=
    (finish_successful laws sum x represented negative area valid .Negative negativeArea
      negativeOrientation backward second).endpointCalls
  have same : direct = reversed :=
    core.result.Result.Ok.inj (Result.ok.inj (directCall.symm.trans reversedCall))
  subst reversed
  exact ⟨reversedLo.trans (congrArg Neg.neg directHi.symm),
    reversedHi.trans (congrArg Neg.neg directLo.symm)⟩

end
end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.finish_selected_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.finish_selected_calls

/-- info: 'Navier.Stokes3SignedNormalCapture.finish_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.finish_successful

/-- info: 'Navier.Stokes3SignedNormalCapture.finish_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.finish_reversal
