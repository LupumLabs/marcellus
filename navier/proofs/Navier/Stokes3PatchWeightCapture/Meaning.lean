import Navier.Stokes3PatchWeightCapture.Funs
import Navier.Stokes3SignedNormalCapture.WeightArithmetic
import Navier.FreeSurfaceResponseDetailBoundSource.Context

/-! The captured two-span candidate retains the X-patch tangent order,
short-circuit zeros and the same signed midpoint phase. -/

namespace Navier.Stokes3PatchWeightCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3PatchWeightCapture (Calls)
open NavierStokes3PatchWeightCapture.cartesian.grid3 (Axis3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate (CertificateRefusal)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row (phase_of sinc_fixed midpoint_word)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row.reference_normal
  (patch_weight phase_enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (PeriodicPatch3 TurnSpan3 RationalTurn3)
open Navier.Stokes3SignedNormalCapture
open Navier.Stokes3PiPilot (Q48Contains SincContains sinc_fixed_successful_encloses)
open Navier.FreeSurface.PhaseSource (arrayWord array_read)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt read_call)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)
open Navier.XPatchPressureScanCapture (RepresentsReal ContainsReal multiply_real)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints)
open NavierStokes3DyadicShiftCapture (NormalizedWord value)

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

noncomputable section

private abbrev Frequency := Array I64 3#usize
private abbrev SincWords := Array I64 2#usize

/-- The stored frequency is read in physical axis order. -/
def frequencyAt (frequency : Frequency) (axis : Fin 3) : I64 :=
  readAt frequency ⟨axis.val, axis.isLt⟩

def turnValue (turn : RationalTurn3) : ℝ := (turn.numerator.val : ℝ) / turn.denominator.val

def spanValue (span : TurnSpan3) : ℝ := (span.numerator.val : ℝ) / span.denominator.val

def sincValue (frequency : I64) (span : TurnSpan3) : ℝ :=
  Real.sinc (Real.pi * (frequency.val : ℝ) * (span.numerator.val : ℝ) / span.denominator.val)

def midpointTurnX (patch : PeriodicPatch3) (frequency : Frequency) : ℝ :=
  (frequencyAt frequency 0).val * turnValue patch.plane +
    (frequencyAt frequency 1).val * (turnValue (arrayWord patch.starts 0) + spanValue (arrayWord patch.spans 0) / 2) +
    (frequencyAt frequency 2).val * (turnValue (arrayWord patch.starts 1) + spanValue (arrayWord patch.spans 1) / 2)

def weightValueX (patch : PeriodicPatch3) (frequency : Frequency) (original : ℝ) : ℝ :=
  sincValue (frequencyAt frequency 1) (arrayWord patch.spans 0) *
    sincValue (frequencyAt frequency 2) (arrayWord patch.spans 1) *
    Real.cos (2 * Real.pi * (midpointTurnX patch frequency + original))

/-- Qualification of the success case of the original `sinc_fixed` call. Both
captures read the identical numerator and denominator fields. -/
def SincSuccess [Calls] : Prop :=
  ∀ (frequency : I64) (span : TurnSpan3) (pi : PhaseWords) (words : SincWords),
    sinc_fixed frequency span pi = ok (.Ok words) →
      NavierStokes3PiPilot.cartesian.stokes3.certificate.observation.row.sinc_fixed
        frequency ⟨span.numerator, span.denominator⟩ pi = ok (.Ok words)

/-- The remaining custody of the actually read midpoint and the caller's original
turn word. The integer removal allows wrapping at the period boundary. -/
def MidpointSuccessX [Calls] (patch : PeriodicPatch3) (frequency : Frequency)
    (original : U64) (originalTurn : ℝ) : Prop :=
  ∀ midpoint, midpoint_word patch frequency = ok midpoint →
    RoundedTurn (core.num.U64.wrapping_add midpoint original) (midpointTurnX patch frequency + originalTurn)

private theorem sinc_bounds [Calls] (qualify : SincSuccess) {frequency : I64} {span : TurnSpan3}
    {pi : PhaseWords} {words : SincWords} (positive : 0 < span.numerator.val ∧ 0 < span.denominator.val)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (actual : sinc_fixed frequency span pi = ok (.Ok words)) : SincContains words (sincValue frequency span) :=
  sinc_fixed_successful_encloses frequency ⟨span.numerator, span.denominator⟩ pi words positive.1 positive.2
    piPositive piBracket (qualify frequency span pi words actual)

private theorem branch_ok {α : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok value : core.result.Result α CertificateRefusal) =
      ok (.Continue value) := rfl

private def zeroWords : SincWords := Array.repeat 2#usize 0#i64

private theorem zero_words (words : SincWords)
    (test : core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 words zeroWords = ok true) :
    words = zeroWords := by
  have eqSpec := Navier.FreeSurfaceResponseDetailBoundSource.Context.array_eq_spec core.cmp.PartialEqI64
    (fun x y => by
      change ok (decide (x ≠ y)) ⦃ b => b ↔ x ≠ y ⦄
      simp only [spec_ok, decide_eq_true_eq]) words zeroWords
  rw [test] at eqSpec
  exact ((spec_ok true).mp eqSpec).mp (by decide)

private theorem sinc_zero_value {words : SincWords} {x : ℝ} (bounds : SincContains words x)
    (test : core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 words zeroWords = ok true) : x = 0 := by
  rw [zero_words words test] at bounds
  have lower := bounds.1
  have upper := bounds.2
  change ((0#i64).val : ℝ) / 281474976710656 ≤ x at lower
  change x ≤ ((0#i64).val : ℝ) / 281474976710656 at upper
  norm_num [show (0#i64).val = 0 by decide] at lower upper
  exact le_antisymm upper lower

private abbrev zeroInterval := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.ZERO

private theorem zero_represents : RepresentsReal zeroInterval 0 := by
  unfold RepresentsReal ContainsReal NormalizedEndpoints zeroInterval
    NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.ZERO
    NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.ZERO
  norm_num [NormalizedWord, value, show (0#i128).val = 0 by decide, show (0#i32).val = 0 by decide]

private theorem one_represents {one : Enclosure} (actual : Enclosure.integer 1#i128 = ok (.Ok one)) :
    RepresentsReal one 1 := by
  obtain ⟨reference, called, normal, low, high⟩ := Navier.XPatchPressureStencilCapture.Integer.enclosure_integer_exact
    1#i128 (by decide)
  have same := core.result.Result.Ok.inj (Result.ok.inj (called.symm.trans actual))
  subst one
  have oneVal : (1#i128).val = 1 := by decide
  simp only [oneVal, Int.cast_one] at low high
  exact ⟨normal, by simp [ContainsReal, low, high]⟩

/-- Success of the emitted straight-line variant contains the signed normalized
X-patch weight. Area and orientation enter at the subsequent finish call. -/
theorem weight_x_successful [Calls] (patch : PeriodicPatch3) (axis : patch.axis = .X)
    (frequency : Frequency) (original : U64) (originalTurn : ℝ) (pi : PhaseWords)
    (positive : ∀ i : Fin 2, 0 < (arrayWord patch.spans i).numerator.val ∧
      0 < (arrayWord patch.spans i).denominator.val)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (sincSuccess : SincSuccess) (midpointSuccess : MidpointSuccessX patch frequency original originalTurn)
    {out : Enclosure} (actual : patch_weight patch frequency original pi = ok (.Ok out)) :
    RepresentsReal out (weightValueX patch frequency originalTurn) := by
  let first := sincValue (frequencyAt frequency 1) (arrayWord patch.spans 0)
  let second := sincValue (frequencyAt frequency 2) (arrayWord patch.spans 1)
  let angle := 2 * Real.pi * (midpointTurnX patch frequency + originalTurn)
  change RepresentsReal out (first * second * Real.cos angle)
  have plus (x : Usize) : (0#usize : Usize) + x = ok x := by
    obtain ⟨sum, called, value⟩ := spec_imp_exists (Usize.add_spec (x := 0#usize) (y := x) (by scalar_tac))
    have same : sum = x := UScalar.eq_of_val_eq (by simpa using value)
    exact same ▸ called
  have rem (x : Usize) (small : x.val < (3#usize).val) : x % 3#usize = ok x := by
    obtain ⟨modulus, called, value⟩ := spec_imp_exists (Usize.rem_spec x (y := 3#usize) (by decide))
    have same : modulus = x := UScalar.eq_of_val_eq (value.trans (Nat.mod_eq_of_lt small))
    exact same ▸ called
  have freqFirst : Array.index_usize frequency 1#usize = ok (frequencyAt frequency 1) :=
    read_call frequency 1#usize (by decide)
  have freqSecond : Array.index_usize frequency 2#usize = ok (frequencyAt frequency 2) :=
    read_call frequency 2#usize (by decide)
  unfold patch_weight at actual
  simp only [NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    axis, bind_tc_ok, NavierStokes3PatchWeightCapture.cartesian.grid3.Axis3.index] at actual
  obtain ⟨oneStatus, oneCall, afterOne⟩ := bind_success (Enclosure.integer 1#i128) _ _ actual
  cases oneStatus
  case Err failure => cases afterOne
  case' Ok one => simp only [branch_ok, bind_tc_ok] at afterOne
  simp only [NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.spans,
    bind_tc_ok, array_read patch.spans 0#usize (by decide), array_read patch.spans 1#usize (by decide),
    plus, rem 1#usize (by decide), freqFirst] at afterOne
  obtain ⟨leftStatus, leftCall, afterLeft⟩ := bind_success (sinc_fixed (frequencyAt frequency 1) (arrayWord patch.spans 0) pi) _ _ afterOne
  cases leftStatus
  case Err failure => cases afterLeft
  case' Ok left => simp only [branch_ok, bind_tc_ok] at afterLeft
  have leftBound : SincContains left first := sinc_bounds sincSuccess (positive 0) piPositive piBracket leftCall
  obtain ⟨zero, testedLeft, afterTest⟩ := bind_success
    (core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 left zeroWords) _ _ afterLeft
  cases zero with
  | true =>
    have same : zeroInterval = out := core.result.Result.Ok.inj (Result.ok.inj afterTest)
    rw [← same, sinc_zero_value leftBound testedLeft, zero_mul, zero_mul]
    exact zero_represents
  | false =>
    simp only [Bool.false_eq_true, if_false, array_read left 0#usize (by decide), array_read left 1#usize (by decide),
      lift, bind_tc_ok] at afterTest
    obtain ⟨aStatus, liftedLeft, afterLift⟩ := bind_success (phase_enclosure (wideSinc left)) _ _ afterTest
    cases aStatus
    case Err failure => cases afterLift
    case' Ok a => simp only [branch_ok, bind_tc_ok] at afterLift
    obtain ⟨xStatus, multipliedLeft, afterLeftMul⟩ := bind_success (Enclosure.multiply one a) _ _ afterLift
    cases xStatus
    case Err failure => cases afterLeftMul
    case' Ok x => simp only [branch_ok, bind_tc_ok] at afterLeftMul
    have xRep := multiply_real (one_represents oneCall) (sinc_words_represent leftBound liftedLeft) multipliedLeft
    simp only [one_mul] at xRep
    simp only [bind_tc_ok, rem 2#usize (by decide), freqSecond] at afterLeftMul
    obtain ⟨rightStatus, rightCall, afterRight⟩ := bind_success (sinc_fixed (frequencyAt frequency 2) (arrayWord patch.spans 1) pi) _ _ afterLeftMul
    cases rightStatus
    case Err failure => cases afterRight
    case' Ok right => simp only [branch_ok, bind_tc_ok] at afterRight
    have rightBound : SincContains right second := sinc_bounds sincSuccess (positive 1) piPositive piBracket rightCall
    obtain ⟨zero, testedRight, afterTest⟩ := bind_success
      (core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 right zeroWords) _ _ afterRight
    cases zero with
    | true =>
      have same : zeroInterval = out := core.result.Result.Ok.inj (Result.ok.inj afterTest)
      rw [← same, sinc_zero_value rightBound testedRight, mul_zero, zero_mul]
      exact zero_represents
    | false =>
      simp only [Bool.false_eq_true, if_false, array_read right 0#usize (by decide), array_read right 1#usize (by decide),
        bind_tc_ok] at afterTest
      obtain ⟨bStatus, liftedRight, afterLift⟩ := bind_success (phase_enclosure (wideSinc right)) _ _ afterTest
      cases bStatus
      case Err failure => cases afterLift
      case' Ok b => simp only [branch_ok, bind_tc_ok] at afterLift
      obtain ⟨yStatus, multipliedRight, afterRightMul⟩ := bind_success (Enclosure.multiply x b) _ _ afterLift
      cases yStatus
      case Err failure => cases afterRightMul
      case' Ok y => simp only [branch_ok, bind_tc_ok] at afterRightMul
      have yRep := multiply_real xRep (sinc_words_represent rightBound liftedRight) multipliedRight
      obtain ⟨midpoint, midpointCall, afterMidpoint⟩ := bind_success (midpoint_word patch frequency) _ _ afterRightMul
      obtain ⟨cosine, phaseCall, afterPhase⟩ := bind_success (phase_of (core.num.U64.wrapping_add midpoint original))
        _ _ afterMidpoint
      simp only [array_read cosine 0#usize (by decide), bind_tc_ok] at afterPhase
      obtain ⟨zStatus, cosineCall, finalCall⟩ := bind_success (phase_enclosure (arrayWord cosine 0)) _ _ afterPhase
      cases zStatus
      case Err failure => cases finalCall
      case' Ok z => simp only [branch_ok, bind_tc_ok] at finalCall
      obtain ⟨cosineBounds, small⟩ := cosine_phase_words _ _ (midpointSuccess midpoint midpointCall) phaseCall
      exact multiply_real yRep (phase_words_represent cosineBounds small cosineCall) finalCall

end
end Navier.Stokes3PatchWeightCapture

/-- info: 'Navier.Stokes3PatchWeightCapture.weight_x_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PatchWeightCapture.weight_x_successful
