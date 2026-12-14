import Navier.Stokes3SignedNormalCapture.Finish
import Navier.XPatchPressureStencilCapture.Integer

/-! Preserve the original Q48 phase endpoints through the selected hull
and exact shift. -/

namespace Navier.Stokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal
  (phase_enclosure)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints min_returns max_returns)
open NavierStokes3DyadicShiftCapture (value shift_enclosure_spec value_of_shift shift_preserves_normalization)
open Navier.XPatchPressureStencilCapture.Integer (enclosure_integer_exact)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt read_call)

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

noncomputable section

abbrev PhaseWords := Array I128 2#usize

def phaseAt (words : PhaseWords) (slot : Fin 2) : I128 :=
  readAt words ⟨slot.val, slot.isLt⟩

private theorem hull_words (x y : Enclosure) (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) :
    ∃ result, Enclosure.hull x y = ok result ∧ NormalizedEndpoints result ∧
      value result.lo = min (value x.lo) (value y.lo) ∧
      value result.hi = max (value x.hi) (value y.hi) := by
  obtain ⟨lo, lc, ln, lv⟩ := min_returns x.lo y.lo xn.1 yn.1
  obtain ⟨hi, hc, hn, hv⟩ := max_returns x.hi y.hi xn.2 yn.2
  change core.cmp.Ord.min.trait_default
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd
    x.lo y.lo = ok lo at lc
  change NavierXPatchPressureScanCapture.core.cmp.Ord.max.default
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.Insts.CoreCmpOrd
    x.hi y.hi = ok hi at hc
  refine ⟨⟨lo, hi⟩, ?_, ⟨ln, hn⟩, lv, hv⟩
  unfold Enclosure.hull NavierXPatchPressureScanCapture.cartesian.stokes3.certificate.dyadic.Enclosure.hull
  rw [lc, bind_tc_ok, hc, bind_tc_ok]

/-- Exact decoding of both returned endpoints when the original signed Q48
integers fit a dyadic significand, including reversed input order. -/
theorem phase_enclosure_exact (words : PhaseWords) (out : Enclosure)
    (loSmall : (phaseAt words 0).val.natAbs < 2 ^ 120)
    (hiSmall : (phaseAt words 1).val.natAbs < 2 ^ 120)
    (actual : phase_enclosure words = ok (.Ok out)) :
    NormalizedEndpoints out ∧
      value out.lo = min ((phaseAt words 0).val : ℚ) ((phaseAt words 1).val : ℚ) / 2 ^ 48 ∧
      value out.hi = max ((phaseAt words 0).val : ℚ) ((phaseAt words 1).val : ℚ) / 2 ^ 48 := by
  let low := phaseAt words 0
  let high := phaseAt words 1
  have lowRead : Array.index_usize words 0#usize = ok low := read_call words 0#usize (by decide)
  have highRead : Array.index_usize words 1#usize = ok high := read_call words 1#usize (by decide)
  obtain ⟨lo, loCall, loNorm, loLow, loHigh⟩ := enclosure_integer_exact low loSmall
  obtain ⟨hi, hiCall, hiNorm, hiLow, hiHigh⟩ := enclosure_integer_exact high hiSmall
  change Enclosure.integer low = ok (.Ok lo) at loCall
  change Enclosure.integer high = ok (.Ok hi) at hiCall
  obtain ⟨hull, hullCall, hullNorm, hullLow, hullHigh⟩ := hull_words lo hi loNorm hiNorm
  have scale : (lift (UScalar.hcast .I32 kernel.FRACTION) : Result I32) = ok 48#i32 := by
    unfold kernel.FRACTION
    rfl
  have negateScale : (-. (48#i32 : I32) : Result I32) = ok (-48)#i32 := by rfl
  unfold phase_enclosure at actual
  rw [lowRead, bind_tc_ok, highRead, bind_tc_ok, loCall, bind_tc_ok] at actual
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hiCall, hullCall, scale, negateScale] at actual
  change NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.capture_roots.shift_enclosure
    hull (-48)#i32 = ok (.Ok out) at actual
  obtain ⟨status, shifted, exact⟩ := shift_enclosure_spec hull (-48)#i32
  rw [actual] at shifted
  cases shifted
  have normalized := shift_preserves_normalization actual hullNorm.1 hullNorm.2
  have nativeShift : ((-48)#i32).val = -48 := by decide
  have power : (2 : ℚ) ^ (48 : Int) = (2 : ℚ) ^ (48 : Nat) := by norm_num
  refine ⟨normalized, ?_, ?_⟩
  · rw [value_of_shift exact.1, hullLow, loLow, hiLow, nativeShift, zpow_neg, power, div_eq_mul_inv]
  · rw [value_of_shift exact.2, hullHigh, loHigh, hiHigh, nativeShift, zpow_neg, power, div_eq_mul_inv]

end
end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.phase_enclosure_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.phase_enclosure_exact
