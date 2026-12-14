import Navier.Stokes3PatchWeightCapture.Meaning
import Navier.Stokes3SignedNormalCapture.Prescribed
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

/-! The captured weight on the original wrapped rectangle is the Fourier
symbol used by the analytic signed reference. -/

namespace Navier.Stokes3PatchWeightCapture

open Aeneas Aeneas.Std Result
open NavierStokes3PatchWeightCapture (Calls)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (PeriodicPatch3 PatchOrientation3 RationalTurn3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row.reference_normal (patch_weight)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)
open Navier.Stokes3SignedNormalCapture (PhaseWords OriginalTurnWord RationalLaws ConversionLaws exactValue)
open Navier.Stokes3PiPilot (Q48Contains)
open Navier.FreeSurface.PhaseSource (arrayWord)
open Navier.XPatchPressureScanCapture (RepresentsReal)
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Trace Navier.Stokes3Analytic.Lattice
open Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open DegreeTwoFixtureNormal (primaryPatch)

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

noncomputable section

/-- Exact patch words in the original X-surface call. Its sign is applied downstream. -/
def primaryWords (orientation : PatchOrientation3) : PeriodicPatch3 :=
  ⟨.X, orientation, ⟨7#u32, 20#u32⟩,
    Array.make 2#usize [⟨9#u32, 10#u32⟩, ⟨22#u32, 25#u32⟩],
    Array.make 2#usize [⟨4#u32, 15#u32⟩, ⟨6#u32, 25#u32⟩]⟩

def decodedMode (frequency : Array I64 3#usize) : Mode := fun i => (frequencyAt frequency i).val

private def primaryOfTurns : Trace.Patch :=
  Patch.ofTurns fixtureLengths 0 true (7/20) ![9/10,22/25] ![4/15,6/25]
    (fun i => by fin_cases i <;> norm_num)

private theorem primary_contact : primaryPatch = primaryOfTurns := by
  unfold primaryPatch primaryOfTurns Patch.ofTurns
  congr 1
  · norm_num [fixtureLengths]
  · funext i
    fin_cases i <;> norm_num [fixtureLengths, tangent, Matrix.cons_val_two]
  · funext i
    fin_cases i <;> norm_num [fixtureLengths, tangent, Matrix.cons_val_two]

/-- The same native X words and mode order give the real normalized patch character. -/
theorem primary_weight_value (orientation : PatchOrientation3) (frequency : Array I64 3#usize)
    (turn : ℝ) :
    weightValueX (primaryWords orientation) frequency turn =
      DegreeTwoSignedRow.patchWeight fixtureLengths primaryPatch (decodedMode frequency) (2 * Real.pi * turn) := by
  rw [primary_contact]
  unfold primaryOfTurns DegreeTwoSignedRow.patchWeight
  rw [HeatRowPhase.angle_ofTurns, HeatRowPhase.symbol_ofTurns]
  change Real.sinc (Real.pi * ((frequencyAt frequency 1).val : ℝ) * 4 / 15) *
    Real.sinc (Real.pi * ((frequencyAt frequency 2).val : ℝ) * 6 / 25) *
    Real.cos (2 * Real.pi * (((frequencyAt frequency 0).val : ℝ) * (7/20) +
      ((frequencyAt frequency 1).val : ℝ) * (9/10 + (4/15) / 2) +
      ((frequencyAt frequency 2).val : ℝ) * (22/25 + (6/25) / 2) + turn)) = _
  simp only [decodedMode, show tangent (0 : Fin 3) 0 = 1 by decide, show tangent (0 : Fin 3) 1 = 2 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_div_assoc]
  congr 2
  ring

/-- The captured weight on either orientation of the original rectangle has the
same unoriented real symbol. The two signed endpoint conversions remain in `Finish`. -/
theorem primary_weight_successful [Calls] (orientation : PatchOrientation3) (frequency : Array I64 3#usize)
    (original : U64) (originalTurn : ℝ) (pi : PhaseWords)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (sincSuccess : SincSuccess) (midpointSuccess : MidpointSuccessX (primaryWords orientation) frequency original originalTurn)
    {out : Enclosure} (actual : patch_weight (primaryWords orientation) frequency original pi = ok (.Ok out)) :
    RepresentsReal out (DegreeTwoSignedRow.patchWeight fixtureLengths primaryPatch
      (decodedMode frequency) (2 * Real.pi * originalTurn)) := by
  rw [← primary_weight_value orientation]
  exact weight_x_successful _ rfl frequency original originalTurn pi
    (fun i => by
      fin_cases i
      · change (0 < (4#u32).val ∧ 0 < (15#u32).val)
        decide
      · change (0 < (6#u32).val ∧ 0 < (25#u32).val)
        decide) piPositive piBracket sincSuccess midpointSuccess actual

/-- The same previous emitted prescribed-cosine leaf using the private captured
weight variant. All other fields retain the original source interfaces. -/
abbrev useCapturedWeight [Calls] (leaves : NavierStokes3SignedNormalCapture.Calls) :
    NavierStokes3SignedNormalCapture.Calls := { leaves with patchWeight := patch_weight }

/-- This composition preserves the signed cosine amplitude once, including an
original prescribed mode outside the velocity lattice. -/
theorem prescribed_primary_successful [Calls] (leaves : NavierStokes3SignedNormalCapture.Calls)
    (rationals : @RationalLaws (useCapturedWeight leaves)) (conversions : @ConversionLaws (useCapturedWeight leaves))
    (orientation : PatchOrientation3) (frequency : Array I64 3#usize) (phase : RationalTurn3)
    (amplitude : ExactRational3) (positive : 0 < amplitude.d.val) (pi : PhaseWords)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (turnLaw : @OriginalTurnWord (useCapturedWeight leaves) phase) (sincSuccess : SincSuccess)
    (midpointSuccess : ∀ turn : U64, turn.val = (phase.numerator.val * 2 ^ 64) / phase.denominator.val →
      MidpointSuccessX (primaryWords orientation) frequency turn (turnValue phase))
    {out : Enclosure}
    (actual : @NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.observation.row.reference_normal.prescribed_cosine
      (useCapturedWeight leaves) (primaryWords orientation) frequency phase amplitude pi = ok (.Ok out)) :
    RepresentsReal out (DegreeTwoSignedRow.patchWeight fixtureLengths primaryPatch
      (decodedMode frequency) (2 * Real.pi * turnValue phase) * (exactValue amplitude : ℝ)) := by
  obtain ⟨_, _, _, _, _, meaning⟩ := @Navier.Stokes3SignedNormalCapture.prescribed_cosine_successful
    (useCapturedWeight leaves) rationals conversions (primaryWords orientation) frequency phase amplitude positive pi turnLaw
    (DegreeTwoSignedRow.patchWeight fixtureLengths primaryPatch (decodedMode frequency) (2 * Real.pi * turnValue phase))
    (fun turn weight value called => primary_weight_successful orientation frequency turn
      (turnValue phase) pi piPositive piBracket sincSuccess (midpointSuccess turn value) called) out actual
  exact meaning

end
end Navier.Stokes3PatchWeightCapture

/-- info: 'Navier.Stokes3PatchWeightCapture.primary_weight_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PatchWeightCapture.primary_weight_successful

/-- info: 'Navier.Stokes3PatchWeightCapture.prescribed_primary_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PatchWeightCapture.prescribed_primary_successful
