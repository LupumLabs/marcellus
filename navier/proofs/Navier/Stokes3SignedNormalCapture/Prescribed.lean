import Navier.Stokes3SignedNormalCapture.Finish

/-! Keep the original physical frequency, rational phase and signed
amplitude through the selected prescribed-cosine return. -/

namespace Navier.Stokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open NavierStokes3SignedNormalCapture (Calls)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.arithmetic (CertificateRational)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row (word)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal
  (patch_weight prescribed_cosine)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch (PeriodicPatch3 RationalTurn3)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)
open NavierStokes3NormalJudgmentCapture.Meaning (value)
open Navier.XPatchPressureScanCapture (RepresentsReal)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 4400000

noncomputable section

private abbrev widen := core.convert.num.FromU64U32.from

/-- The still-opaque native word leaf, restricted to the admitted original
turn and its actual multiplier one. -/
def OriginalTurnWord [Calls] (phase : RationalTurn3) : Prop :=
  0 < phase.denominator.val ∧ phase.numerator.val < phase.denominator.val ∧
    ∀ turn, word 1#i128 (widen phase.numerator) (widen phase.denominator) = ok turn →
      turn.val = (phase.numerator.val * 2 ^ 64) / phase.denominator.val

private theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl

/-- The prescribed cosine call scales exactly the selected weight associated
with the original frequency and original encoded turn. Its signed amplitude
appears once, including for a frequency outside the velocity lattice. -/
theorem prescribed_cosine_successful [Calls] (rationals : RationalLaws) (conversions : ConversionLaws)
    (patch : PeriodicPatch3) (frequency : Array I64 3#usize) (phase : RationalTurn3)
    (amplitude : ExactRational3) (positive : 0 < amplitude.d.val) (pi : Array I128 2#usize)
    (turnLaw : OriginalTurnWord phase) (average : ℝ)
    (weightLaw : ∀ (turn : U64) (weight : Enclosure),
      turn.val = (phase.numerator.val * 2 ^ 64) / phase.denominator.val →
      patch_weight patch frequency turn pi = ok (.Ok weight) → RepresentsReal weight average)
    (out : Enclosure) (actual : prescribed_cosine patch frequency phase amplitude pi = ok (.Ok out)) :
    ∃ (turn : U64) (weight : Enclosure),
      word 1#i128 (widen phase.numerator) (widen phase.denominator) = ok turn ∧
      turn.val = (phase.numerator.val * 2 ^ 64) / phase.denominator.val ∧
      patch_weight patch frequency turn pi = ok (.Ok weight) ∧
      RepresentsReal out (average * (exactValue amplitude : ℝ)) := by
  unfold prescribed_cosine at actual
  simp only [NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.geometry.RationalTurn3.numerator,
    NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.geometry.RationalTurn3.denominator,
    lift, bind_tc_ok] at actual
  obtain ⟨turn, turnCall, tail⟩ :=
    bind_success (word 1#i128 (widen phase.numerator) (widen phase.denominator)) _ _ actual
  obtain ⟨status, weightCall, tail⟩ := bind_success (patch_weight patch frequency turn pi) _ _ tail
  cases status with
  | Err refusal => cases tail
  | Ok weight =>
    simp only [branch_ok, bind_tc_ok] at tail
    obtain ⟨packed, conversion, scale⟩ := bind_success (CertificateRational.exact amplitude) _ _ tail
    have turnValue := turnLaw.2.2 turn turnCall
    obtain ⟨valid, amplitudeValue⟩ := rationals.exact amplitude packed positive conversion
    have scaled := scale_successful conversions (weightLaw turn weight turnValue weightCall) packed valid scale
    rw [amplitudeValue] at scaled
    exact ⟨turn, weight, turnCall, turnValue, weightCall, scaled⟩

end
end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.prescribed_cosine_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.prescribed_cosine_successful
