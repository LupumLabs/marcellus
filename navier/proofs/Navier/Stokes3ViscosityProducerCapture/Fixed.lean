import Navier.Stokes3ViscosityProducerCapture.FixedMath

/-! Outward Q48 conversion of a successful exact-rational source call. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

namespace Fixed

abbrev Scale : Nat := 2 ^ 48

def Encloses (x : Rational) (out : Array I128 2#usize) : Prop :=
  (out.val[0]!.val : ℚ) ≤ (Scale : ℚ) * rationalValue x ∧
    (Scale : ℚ) * rationalValue x ≤ (out.val[1]!.val : ℚ)

private def signedFinish (x magnitude up : Rational) (units : I128) :
    Result (core.result.Result (Array I128 2#usize) cartesian.stokes3.certificate.CertificateRefusal) := do
  let equal ← CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq up magnitude
  let below ← if equal then ok units else units - 1#i128
  let negative ← CertificateRational.is_negative x
  if negative then
    let low ← -. units
    let high ← -. below
    ok (.Ok (Array.make 2#usize [low, high]))
  else ok (.Ok (Array.make 2#usize [below, units]))

private theorem signed_finish_encloses (x magnitude up : Rational) (units : I128)
    (out : Array I128 2#usize) (magnitudeValue : rationalValue magnitude = |rationalValue x|)
    (unitsValue : (units.val : ℚ) = (Scale : ℚ) * rationalValue up)
    (lower : (Scale : ℚ) * rationalValue magnitude ≤ (units.val : ℚ))
    (upper : (units.val : ℚ) ≤ (Scale : ℚ) * rationalValue magnitude + 1)
    (called : signedFinish x magnitude up units = ok (.Ok out)) : Encloses x out := by
  unfold signedFinish at called
  obtain ⟨equal, equalCall, continuation⟩ := bind_successful _ _ _ called
  obtain ⟨below, belowCall, continuation⟩ := bind_successful _ _ _ continuation
  have belowBounds : (below.val : ℚ) ≤ (Scale : ℚ) * rationalValue magnitude ∧
      (Scale : ℚ) * rationalValue magnitude ≤ (units.val : ℚ) := by
    refine ⟨?_, lower⟩
    cases equal with
    | true =>
        have same := rational_eq_true up magnitude equalCall
        have actual : units = below := by simpa only [reduceIte, Result.ok.injEq] using belowCall
        rw [← actual, unitsValue, same]
    | false =>
        simp only [Bool.false_eq_true, reduceIte] at belowCall
        have meaning := IScalar.sub_equiv units 1#i128
        rw [belowCall] at meaning
        have value : below.val = units.val - 1 := meaning.2.1
        have valueRat : (below.val : ℚ) = (units.val : ℚ) - 1 := by exact_mod_cast value
        linarith
  simp only [CertificateRational.is_negative, bind_tc_ok] at continuation
  have signed := FixedMath.signed_absolute x
  cases negative : x.negative with
  | false =>
      simp only [negative, Bool.false_eq_true, reduceIte] at continuation signed
      have same : Array.make 2#usize [below, units] = out := core.result.Result.Ok.inj (Result.ok.inj continuation)
      rw [← same]
      simp only [Encloses, Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [signed, ← magnitudeValue]
      exact belowBounds
  | true =>
      simp only [negative, reduceIte] at continuation signed
      obtain ⟨low, lowCall, continuation⟩ := bind_successful _ _ _ continuation
      obtain ⟨high, highCall, continuation⟩ := bind_successful _ _ _ continuation
      have same : Array.make 2#usize [low, high] = out := core.result.Result.Ok.inj (Result.ok.inj continuation)
      have lowValue : (low.val : ℚ) = -(units.val : ℚ) := by
        exact_mod_cast FixedMath.negate_successful units low lowCall
      have highValue : (high.val : ℚ) = -(below.val : ℚ) := by
        exact_mod_cast FixedMath.negate_successful below high highCall
      rw [← same]
      simp only [Encloses, Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [lowValue, highValue, signed, ← magnitudeValue]
      constructor <;> nlinarith [belowBounds.1, belowBounds.2]

private def acceptUnits (x magnitude up : Rational) (option : Option I128) :
    Result (core.result.Result (Array I128 2#usize) cartesian.stokes3.certificate.CertificateRefusal) := do
  let reply ← core.option.Option.ok_or option cartesian.stokes3.certificate.CertificateRefusal.Capacity
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue units => signedFinish x magnitude up units
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array I128 2#usize) (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual

private def packFixed (x magnitude up : Rational) (parts : Bool × U128 × U128) :
    Result (core.result.Result (Array I128 2#usize) cartesian.stokes3.certificate.CertificateRefusal) := do
  let (_, n, d) := parts
  let scale ← 1#u128 <<< row.kernel.FRACTION
  let quotient ← scale / d
  let product ← lift (U128.checked_mul n quotient)
  let option ← core.option.Option.and_then
    row.fixed.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionI128 product ()
  acceptUnits x magnitude up option

private theorem pack_fixed_encloses (x magnitude up : Rational) (negative : Bool) (n d : U128)
    (out : Array I128 2#usize) (magnitudeValue : rationalValue magnitude = |rationalValue x|)
    (valid : Valid up) (clear : up.negative = false) (grid : denominator up ∣ Scale)
    (lower : (Scale : ℚ) * rationalValue magnitude ≤ (Scale : ℚ) * rationalValue up)
    (upper : (Scale : ℚ) * rationalValue up ≤ (Scale : ℚ) * rationalValue magnitude + 1)
    (partsCall : CertificateRational.narrow_parts up = ok (some (negative, n, d)))
    (called : packFixed x magnitude up (negative, n, d) = ok (.Ok out)) : Encloses x out := by
  have dPositive := NarrowParts.narrow_parts_denominator_pos up negative n d valid partsCall
  let scale : U128 := 281474976710656#u128
  have scaleValue : scale.val = Scale := by decide
  have scaleCall : (1#u128 <<< row.kernel.FRACTION) = ok scale := by
    obtain ⟨actual, actualCall, actualValue, _⟩ := spec_imp_exists
      (U128.ShiftLeft_spec 1#u128 row.kernel.FRACTION (by rw [row.kernel.FRACTION]; decide))
    have same : actual = scale := UScalar.eq_of_val_eq (by
      rw [actualValue, row.kernel.FRACTION]
      norm_num [Nat.shiftLeft_eq, U128.size, U128.numBits, scale])
    exact same ▸ actualCall
  obtain ⟨quotient, quotientCall, quotientValue⟩ := UScalar.div_spec scale dPositive.ne'
  unfold packFixed at called
  dsimp! only at called
  rw [scaleCall, bind_tc_ok, quotientCall, bind_tc_ok] at called
  have productMeaning := U128.checked_mul_bv_spec n quotient
  cases productCall : U128.checked_mul n quotient with
  | none =>
      simp only [productCall, lift, bind_tc_ok, core.option.Option.and_then, acceptUnits,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok] at called
      cases called
  | some packed =>
      rw [productCall] at productMeaning
      simp only [productCall, lift, bind_tc_ok, core.option.Option.and_then] at called
      obtain ⟨option, castCall, continuation⟩ := bind_successful _ _ _ called
      cases option with
      | none =>
          simp only [acceptUnits, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok] at continuation
          cases continuation
      | some units =>
          simp only [acceptUnits, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok] at continuation
          have castValue := FixedMath.cast_units packed units castCall
          have packedValue : packed.val = n.val * (Scale / d.val) := by
            rw [productMeaning.2.1, quotientValue, scaleValue]
          have unitsValue : (units.val : ℚ) = (Scale : ℚ) * rationalValue up := by
            have castRat : (units.val : ℚ) = (packed.val : ℚ) := by exact_mod_cast castValue
            rw [castRat, packedValue]
            exact FixedMath.scaled_numerator up n d negative 48 clear valid grid partsCall
          exact signed_finish_encloses x magnitude up units out magnitudeValue unitsValue
            (unitsValue.symm ▸ lower) (unitsValue.symm ▸ upper) continuation

private def afterCeiling (x magnitude up : Rational) :
    Result (core.result.Result (Array I128 2#usize) cartesian.stokes3.certificate.CertificateRefusal) := do
  let option ← CertificateRational.narrow_parts up
  let reply ← core.option.Option.ok_or option cartesian.stokes3.certificate.CertificateRefusal.Capacity
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue parts => packFixed x magnitude up parts
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array I128 2#usize) (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual

private theorem after_ceiling_encloses (x magnitude up : Rational) (out : Array I128 2#usize)
    (magnitudeValue : rationalValue magnitude = |rationalValue x|)
    (valid : Valid up) (clear : up.negative = false) (grid : denominator up ∣ Scale)
    (lower : (Scale : ℚ) * rationalValue magnitude ≤ (Scale : ℚ) * rationalValue up)
    (upper : (Scale : ℚ) * rationalValue up ≤ (Scale : ℚ) * rationalValue magnitude + 1)
    (called : afterCeiling x magnitude up = ok (.Ok out)) : Encloses x out := by
  unfold afterCeiling at called
  obtain ⟨option, partsCall, continuation⟩ := bind_successful _ _ _ called
  cases option with
  | none =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at continuation
      cases continuation
  | some parts =>
      obtain ⟨negative, n, d⟩ := parts
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continuation
      exact pack_fixed_encloses x magnitude up negative n d out magnitudeValue valid clear grid lower upper partsCall continuation

end Fixed

/-- The actual checked source conversion encloses every valid signed exact rational. -/
theorem fixed_encloses (input : Rational) (out : Array I128 2#usize) (valid : Valid input)
    (called : row.fixed input = ok (.Ok out)) :
    (out.val[0]!.val : ℚ) ≤ (2 ^ 48 : ℚ) * rationalValue input ∧
      (2 ^ 48 : ℚ) * rationalValue input ≤ (out.val[1]!.val : ℚ) := by
  unfold row.fixed at called
  obtain ⟨magnitude, magnitudeCall, continuation⟩ := bind_successful _ _ _ called
  have magnitudeMeaning := rational_absolute_value input valid
  rw [magnitudeCall, spec_ok] at magnitudeMeaning
  obtain ⟨magnitudeValid, _, _, _, magnitudeValue⟩ := magnitudeMeaning
  obtain ⟨reply, ceilingCall, continuation⟩ := bind_successful _ _ _ continuation
  change (do
    let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
    match flow with
    | .Continue up => Fixed.afterCeiling input magnitude up
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array I128 2#usize) (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual) =
    ok (.Ok out) at continuation
  obtain ⟨up, replyOk, continuation⟩ :=
    try_successful (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) reply
      (Fixed.afterCeiling input magnitude) out
      (by cases reply <;>
        simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continuation)
  rw [replyOk] at ceilingCall
  have bound := dyadic_ceiling_successful magnitude up row.kernel.FRACTION magnitudeValid ceilingCall
  rw [row.kernel.FRACTION] at bound
  obtain ⟨upValid, clear, grid, lower, upper⟩ := bound
  exact Fixed.after_ceiling_encloses input magnitude up out magnitudeValue upValid clear grid lower upper continuation

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.fixed_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.fixed_encloses
