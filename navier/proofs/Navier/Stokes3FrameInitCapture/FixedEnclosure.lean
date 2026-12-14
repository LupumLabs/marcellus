import Navier.Stokes3FrameInitCapture.PhaseNormalization
import Navier.Stokes3ViscosityProducerCapture.Fixed
import Navier.Stokes3ViscosityProducerCapture.RationalOperations
import Navier.Stokes3ViscosityProducerCapture.LimbShiftLeft

/-! Successful dyadic conversion retains the exact value before outward Q48 rounding. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture

namespace Navier.Stokes3FrameInitCapture.FixedEnclosure

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Dyadic := dyadic.Dyadic
abbrev Enclosure := dyadic.Enclosure
abbrev Words := PhaseNormalization.Words

def dyadicValue (x : Dyadic) : ℚ := (x.mantissa.val : ℚ) * (2 : ℚ) ^ x.exponent.val

def rawContains (x : Enclosure) (value : ℝ) : Prop :=
  (dyadicValue x.lo : ℝ) ≤ value ∧ value ≤ (dyadicValue x.hi : ℝ)

theorem from_dyadic_successful (negative : Bool) (magnitude : U128) (exponent : I32)
    (out : Rational)
    (called : arithmetic.CertificateRational.from_dyadic negative magnitude exponent = ok (.Ok out)) :
    Valid out ∧ rationalValue out =
      (if negative then -1 else 1) * (magnitude.val : ℚ) * (2 : ℚ) ^ exponent.val := by
  unfold arithmetic.CertificateRational.from_dyadic at called
  obtain ⟨shift, shiftCall, continuation⟩ := bind_successful _ _ _ called
  have shiftMeaning := Scalar.unsigned_abs32_spec exponent
  rw [shiftCall, spec_ok] at shiftMeaning
  by_cases nonnegative : exponent >= 0#i32
  · simp only [if_pos nonnegative] at continuation
    obtain ⟨a, aCall, continuation⟩ := bind_successful _ _ _ continuation
    obtain ⟨reply, shiftLeftCall, continuation⟩ := bind_successful _ _ _ continuation
    have aValue := from_u128_successful magnitude a aCall
    cases reply with
    | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok] at continuation
        cases continuation
    | Ok numerator =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continuation
        obtain ⟨denominator, denominatorCall, continuation⟩ := bind_successful _ _ _ continuation
        obtain ⟨actual, reduceCall, finish⟩ := bind_successful _ _ _ continuation
        have same : actual = out := core.result.Result.Ok.inj (Result.ok.inj finish)
        subst actual
        have denValue := from_u128_successful 1#u128 denominator denominatorCall
        change wordsValue denominator = 1 at denValue
        have numValue := shift_left_successful a numerator shift shiftLeftCall
        have positive : 0 < wordsValue denominator := by rw [denValue]; decide
        have reduced := reduce_spec negative numerator denominator positive
        rw [reduceCall, spec_ok] at reduced
        refine ⟨reduced.1, ?_⟩
        have sign : 0 ≤ exponent.val := by scalar_tac
        have exponentValue : exponent.val = (shift.val : Int) := by
          rw [shiftMeaning, Int.natCast_natAbs, abs_of_nonneg sign]
        rw [reduced.2.2.1, numValue, aValue, denValue, exponentValue]
        simp only [RationalMath.signedFraction, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, div_one, zpow_natCast]
        ring
  · simp only [if_neg nonnegative] at continuation
    obtain ⟨numerator, numeratorCall, continuation⟩ := bind_successful _ _ _ continuation
    obtain ⟨a, aCall, continuation⟩ := bind_successful _ _ _ continuation
    obtain ⟨reply, shiftLeftCall, continuation⟩ := bind_successful _ _ _ continuation
    have numValue := from_u128_successful magnitude numerator numeratorCall
    have aValue := from_u128_successful 1#u128 a aCall
    change wordsValue a = 1 at aValue
    cases reply with
    | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok] at continuation
        cases continuation
    | Ok denominator =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continuation
        obtain ⟨actual, reduceCall, finish⟩ := bind_successful _ _ _ continuation
        have same : actual = out := core.result.Result.Ok.inj (Result.ok.inj finish)
        subst actual
        have denValue := shift_left_successful a denominator shift shiftLeftCall
        have positive : 0 < wordsValue denominator := by rw [denValue, aValue]; positivity
        have reduced := reduce_spec negative numerator denominator positive
        rw [reduceCall, spec_ok] at reduced
        refine ⟨reduced.1, ?_⟩
        have sign : exponent.val < 0 := by scalar_tac
        have exponentValue : exponent.val = -(shift.val : Int) := by
          rw [shiftMeaning, Int.natCast_natAbs, abs_of_neg sign]
          omega
        rw [reduced.2.2.1, numValue, denValue, aValue, exponentValue]
        simp only [RationalMath.signedFraction, one_mul, Nat.cast_pow, Nat.cast_ofNat,
          zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem to_rational_successful (x : Dyadic) (out : Rational)
    (called : dyadic.Dyadic.to_rational x = ok (.Ok out)) :
    Valid out ∧ rationalValue out = dyadicValue x := by
  unfold dyadic.Dyadic.to_rational dyadic.Dyadic.is_negative at called
  simp only [bind_tc_ok] at called
  obtain ⟨magnitude, magnitudeCall, continuation⟩ := bind_successful _ _ _ called
  obtain ⟨reply, fromCall, continuation⟩ := bind_successful _ _ _ continuation
  have magnitudeMeaning := unsigned_abs_spec x.mantissa
  rw [magnitudeCall, spec_ok] at magnitudeMeaning
  cases reply with
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        CertificateRefusal.Insts.CoreConvertFromCapacity.from, bind_tc_ok] at continuation
      cases continuation
  | Ok actual =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continuation
      have same : actual = out := core.result.Result.Ok.inj (Result.ok.inj continuation)
      subst actual
      obtain ⟨valid, value⟩ := from_dyadic_successful (x.mantissa < 0#i128)
        magnitude x.exponent out fromCall
      refine ⟨valid, ?_⟩
      have signed := RationalOperations.signed_natAbs x.mantissa.val 1
      simp only [RationalMath.signedFraction, Nat.cast_one, div_one] at signed
      rw [dyadicValue, value, magnitudeMeaning]
      have sign : decide (x.mantissa < 0#i128) = decide (x.mantissa.val < 0) := by
        simp only [IScalar.lt_equiv]
        rfl
      rw [sign, signed]

theorem fixed_enclosure_endpoints (x : Enclosure) (out : Words)
    (called : observation.row.fixed_enclosure x = ok (.Ok out)) :
    (out.val[0]!.val : ℚ) ≤ (2 ^ 48 : ℚ) * dyadicValue x.lo ∧
      (2 ^ 48 : ℚ) * dyadicValue x.hi ≤ (out.val[1]!.val : ℚ) := by
  unfold observation.row.fixed_enclosure dyadic.Enclosure.lower dyadic.Enclosure.upper at called
  simp only [bind_tc_ok] at called
  obtain ⟨lowerReply, lowerCall, continuation⟩ := bind_successful _ _ _ called
  cases lowerReply with
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok] at continuation
      cases continuation
  | Ok lower =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continuation
      obtain ⟨lowerFixedReply, lowerFixedCall, continuation⟩ := bind_successful _ _ _ continuation
      cases lowerFixedReply with
      | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok] at continuation
          cases continuation
      | Ok lowerFixed =>
          simp only [bind_tc_ok] at continuation
          obtain ⟨lo, loCall, continuation⟩ := bind_successful _ _ _ continuation
          obtain ⟨upperReply, upperCall, continuation⟩ := bind_successful _ _ _ continuation
          cases upperReply with
          | Err error =>
              simp only [bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok] at continuation
              cases continuation
          | Ok upper =>
              simp only [bind_tc_ok] at continuation
              obtain ⟨upperFixedReply, upperFixedCall, continuation⟩ := bind_successful _ _ _ continuation
              cases upperFixedReply with
              | Err error =>
                  simp only [bind_tc_ok,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    bind_tc_ok] at continuation
                  cases continuation
              | Ok upperFixed =>
                  simp only [bind_tc_ok] at continuation
                  obtain ⟨hi, hiCall, finish⟩ := bind_successful _ _ _ continuation
                  have same : Array.make 2#usize [lo, hi] = out :=
                    core.result.Result.Ok.inj (Result.ok.inj finish)
                  obtain ⟨lowerValid, lowerValue⟩ := to_rational_successful x.lo lower lowerCall
                  obtain ⟨upperValid, upperValue⟩ := to_rational_successful x.hi upper upperCall
                  have lowerBound := (fixed_encloses lower lowerFixed lowerValid lowerFixedCall).1
                  have upperBound := (fixed_encloses upper upperFixed upperValid upperFixedCall).2
                  have loValue := Array.index_usize_spec lowerFixed 0#usize (by simp only [Array.length, lowerFixed.length_eq]; decide)
                  have hiValue := Array.index_usize_spec upperFixed 1#usize (by simp only [Array.length, upperFixed.length_eq]; decide)
                  rw [loCall, spec_ok] at loValue
                  rw [hiCall, spec_ok] at hiValue
                  rw [← same]
                  simp only [Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ]
                  rw [lowerValue] at lowerBound
                  rw [upperValue] at upperBound
                  simp only [getElem!_pos lowerFixed.val 0
                    (by rw [lowerFixed.length_eq]; decide)] at lowerBound
                  simp only [getElem!_pos upperFixed.val 1
                    (by rw [upperFixed.length_eq]; decide)] at upperBound
                  exact ⟨loValue ▸ lowerBound, hiValue ▸ upperBound⟩

theorem fixed_enclosure_encloses (x : Enclosure) (out : Words) (value : ℝ)
    (called : observation.row.fixed_enclosure x = ok (.Ok out)) (member : rawContains x value) :
    PhaseNormalization.Contains out value := by
  obtain ⟨lower, upper⟩ := fixed_enclosure_endpoints x out called
  have lowerReal : (out.val[0]!.val : ℝ) ≤ (2 ^ 48 : ℝ) * (dyadicValue x.lo : ℝ) := by
    exact_mod_cast lower
  have upperReal : (2 ^ 48 : ℝ) * (dyadicValue x.hi : ℝ) ≤ (out.val[1]!.val : ℝ) := by
    exact_mod_cast upper
  have endpoint0 : PhaseNormalization.endpoint out 0 = out.val[0]! := by
    simp only [PhaseNormalization.endpoint, Fin.val_zero, getElem!_pos out.val 0
      (by rw [out.length_eq]; decide)]
  have endpoint1 : PhaseNormalization.endpoint out 1 = out.val[1]! := by
    simp only [PhaseNormalization.endpoint, Fin.val_one, getElem!_pos out.val 1
      (by rw [out.length_eq]; decide)]
  unfold PhaseNormalization.Contains
  rw [endpoint0, endpoint1]
  constructor
  · apply le_trans ((div_le_iff₀ (by norm_num [PhaseNormalization.scale] :
        (0 : ℝ) < PhaseNormalization.scale)).2 ?_) member.1
    simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat, mul_comm] using lowerReal
  · apply le_trans member.2 ((le_div_iff₀ (by norm_num [PhaseNormalization.scale] :
        (0 : ℝ) < PhaseNormalization.scale)).2 ?_)
    simpa only [PhaseNormalization.scale, Int.cast_pow, Int.cast_ofNat, mul_comm] using upperReal

end Navier.Stokes3FrameInitCapture.FixedEnclosure

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosure.from_dyadic_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosure.from_dyadic_successful

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosure.to_rational_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosure.to_rational_successful

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosure.fixed_enclosure_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosure.fixed_enclosure_endpoints

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosure.fixed_enclosure_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosure.fixed_enclosure_encloses
