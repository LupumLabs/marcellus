import Navier.XPatchPressureMarginCapture.Funs
import Navier.XPatchPressureRatioCapture.Round
import Navier.XPatchPressureStencilCapture.Binary64

open Aeneas Aeneas.Std Result
open NavierXPatchPressureMarginCapture
open cartesian.stokes3.certificate
open dyadic
open patch_pressure
open Navier.XPatchPressureRatioCapture (bind_ok)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (finite_decoded_return)
open Navier.SourceProofs.Arithmetic.Signed (scaledFinite decoded_signed)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open NavierStokes3DyadicShiftCapture (NormalizedWord value)
open NavierStokes3DyadicProductCapture
  (NormalizedEndpoints Contains multiply_enclosure_outward cmp_returns)

namespace Navier.XPatchPressureMarginCapture

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure BoundsNormalized (bounds : Bounds) : Prop where
  defect : NormalizedWord bounds.defect_upper.mantissa bounds.defect_upper.exponent
  residual : NormalizedWord bounds.residual_upper.mantissa bounds.residual_upper.exponent
  gap : NormalizedWord bounds.gap_lower.mantissa bounds.gap_lower.exponent

/-- Admission keeps the original finite binary64 decoding and requires its
nonnegative sign, allowing both stored encodings of zero. -/
theorem radius_word_sound (bits : U64) (radius : binary64.Finite)
    (actual : radius_word bits = ok (some radius)) :
    binary64.Finite.from_bits bits = ok (some radius) ∧ 0 ≤ rationalWord bits := by
  unfold radius_word at actual
  obtain ⟨decoded, called, tail⟩ := bind_ok (binary64.Finite.from_bits bits) _ _ actual
  cases decoded with
  | none => cases tail
  | some decoded =>
    change NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some (decide (¬ decoded.negative = true)) decoded =
      ok (some radius) at tail
    by_cases negative : decoded.negative = true
    · simp [negative, NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some] at tail
    · have nonnegative : decoded.negative = false := Bool.eq_false_of_not_eq_true negative
      have same : decoded = radius := by
        simpa [nonnegative, NavierXPatchPressureLaplacianCapture.core.bool.Bool.then_some] using tail
      subst radius
      refine ⟨called, ?_⟩
      rw [rationalWord, ← decoded_signed bits decoded (finite_decoded_return bits decoded called)]
      simp only [scaledFinite, nonnegative, Bool.false_eq_true, if_false]
      positivity

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private def point (word : dyadic.Dyadic) : Enclosure := ⟨word, word⟩

private theorem point_returns (word : dyadic.Dyadic) : Enclosure.point word = ok (point word) := rfl

private theorem point_contains (word : dyadic.Dyadic) : Contains (point word) (value word) :=
  ⟨le_rfl, le_rfl⟩

private theorem point_normalized (word : dyadic.Dyadic) (norm : NormalizedWord word.mantissa word.exponent) :
    NormalizedEndpoints (point word) := ⟨norm, norm⟩

private theorem order_returns (a b : dyadic.Dyadic) (an : NormalizedWord a.mantissa a.exponent)
    (bn : NormalizedWord b.mantissa b.exponent) :
    NavierXPatchPressureMarginCapture.core.cmp.PartialOrd.le.default
      Dyadic.Insts.CoreCmpPartialOrdDyadic a b = ok (decide (value a ≤ value b)) := by
  change (do
    let z ← NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp a b
    ok (decide (z = some Ordering.lt ∨ z = some Ordering.eq))) = _
  simp only [NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp,
    cmp_returns a b an bn, bind_tc_ok, Option.some.injEq, compare_lt_iff_lt, compare_eq_iff_eq,
    le_iff_lt_or_eq]

/-- The Boolean compares the actual upper left endpoint with the actual lower
right endpoint, irrespective of whether the exact operands straddle. -/
theorem compare_margin_endpoints (bounds : Bounds) (normalized : BoundsNormalized bounds)
    (bits : U64) (radius : binary64.Finite)
    (decoded : binary64.Finite.from_bits bits = ok (some radius)) (passed : Bool)
    (actual : compare_margin bounds radius = ok (.Ok passed)) :
    ∃ upper lower : dyadic.Dyadic,
      value bounds.defect_upper * value bounds.residual_upper ≤ value upper ∧
      value lower ≤ (value bounds.gap_lower * rationalWord bits) ^ 2 ∧
      passed = decide (value upper ≤ value lower) := by
  unfold compare_margin at actual
  simp only [point_returns, bind_tc_ok] at actual
  obtain ⟨status, leftCall, actual⟩ := bind_ok
    (Enclosure.multiply (point bounds.defect_upper) (point bounds.residual_upper)) _ _ actual
  cases status
  case Err refused => cases actual
  case' Ok left => simp only [branch_ok, bind_tc_ok, Enclosure.upper] at actual
  obtain ⟨status, radiusCall, actual⟩ := bind_ok (finite_point radius) _ _ actual
  cases status
  case Err refused => cases actual
  case' Ok radiusPoint => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, scaledCall, actual⟩ := bind_ok (Enclosure.multiply (point bounds.gap_lower) radiusPoint) _ _ actual
  cases status
  case Err refused => cases actual
  case' Ok scaled => simp only [branch_ok, bind_tc_ok] at actual
  obtain ⟨status, rightCall, actual⟩ := bind_ok (Enclosure.multiply scaled scaled) _ _ actual
  cases status
  case Err refused => cases actual
  case' Ok right =>
    simp only [branch_ok, bind_tc_ok] at actual
    have lowCall : Enclosure.lower right = ok right.lo := rfl
    rw [lowCall, bind_tc_ok] at actual
  have leftSpec := multiply_enclosure_outward
    (point_normalized bounds.defect_upper normalized.defect) (point_normalized bounds.residual_upper normalized.residual)
    (point_contains _) (point_contains _) leftCall
  obtain ⟨radiusNorm, radiusLo, radiusHi⟩ := Navier.XPatchPressureStencilCapture.Binary64.finite_point_exact
    bits radius radiusPoint decoded radiusCall
  have scaledSpec := multiply_enclosure_outward (point_normalized bounds.gap_lower normalized.gap) radiusNorm
    (point_contains _) ⟨radiusLo.le, radiusHi.ge⟩ scaledCall
  have rightSpec := multiply_enclosure_outward scaledSpec.1 scaledSpec.1 scaledSpec.2 scaledSpec.2 rightCall
  rw [order_returns left.hi right.lo leftSpec.1.2 rightSpec.1.1, bind_tc_ok] at actual
  have compared := core.result.Result.Ok.inj (Result.ok.inj actual)
  exact ⟨left.hi, right.lo, leftSpec.2.2, by simpa only [pow_two] using rightSpec.2.1, compared.symm⟩

/-- The actual true branch proves the exact scalar inequality for the retained
outward words and admitted binary64 radius. -/
theorem compare_margin_true (bounds : Bounds) (normalized : BoundsNormalized bounds)
    (bits : U64) (radius : binary64.Finite) (decoded : radius_word bits = ok (some radius))
    (actual : compare_margin bounds radius = ok (.Ok true)) :
    0 ≤ rationalWord bits ∧
      value bounds.defect_upper * value bounds.residual_upper ≤ (value bounds.gap_lower * rationalWord bits) ^ 2 := by
  obtain ⟨decode, nonnegative⟩ := radius_word_sound bits radius decoded
  obtain ⟨upper, lower, lifted, fallen, checked⟩ :=
    compare_margin_endpoints bounds normalized bits radius decode true actual
  have ordered : value upper ≤ value lower := of_decide_eq_true checked.symm
  exact ⟨nonnegative, lifted.trans (ordered.trans fallen)⟩

end Navier.XPatchPressureMarginCapture

/-- info: 'Navier.XPatchPressureMarginCapture.radius_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.radius_word_sound

/-- info: 'Navier.XPatchPressureMarginCapture.compare_margin_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.compare_margin_endpoints

/-- info: 'Navier.XPatchPressureMarginCapture.compare_margin_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureMarginCapture.compare_margin_true
