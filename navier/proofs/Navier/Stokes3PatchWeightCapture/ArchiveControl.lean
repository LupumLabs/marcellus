import Navier.Stokes3PatchWeightCapture.Primary
import Navier.Stokes3SignedNormalCapture.Archive
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedContinuation
import Navier.Stokes3PiPilot.Composition

/-! The first positive archive row retains its exact X coefficient words,
physical frequency and original phase in the private weight contact. -/

namespace Navier.Stokes3PatchWeightCapture

open Aeneas Aeneas.Std Result
open NavierStokes3PatchWeightCapture (Calls)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row.reference_normal (patch_weight)
open NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection (RawIndex secondRows)
open Navier.Stokes3SignedNormalCapture (exactValue archive001X coefficientAt archive001_x_words)
open Navier.Stokes3PiPilot (piWords pi_words_enclose)
open Navier.XPatchPressureScanCapture (RepresentsReal)
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Lattice Navier.Stokes3Analytic.Reference
open Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal (primaryPatch)

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

noncomputable section

private def firstRaw : RawIndex := (0, 0, 1)
private def firstFrequency : Array I64 3#usize := Array.make 3#usize [2#i64, 1#i64, (-1)#i64]
private def originalTurns : Fin 3 → ℝ := fun i => (PrimarySeeds.turns i : ℝ)

/-- The original positive raw index `(0,0,1)` supplies the same untouched archive
row and the original `K(0,0,1)` patch angle. -/
theorem archive001_contact [Calls] (sincSuccess : SincSuccess) (original : U64)
    (midpoint : MidpointSuccessX (primaryWords .Positive) firstFrequency original
      (∑ i, (firstRaw.mode i : ℝ) * originalTurns i)) {out : Enclosure}
    (actual : patch_weight (primaryWords .Positive) firstFrequency original piWords = ok (.Ok out)) :
    ((secondRows.find? (fun row => row.index == firstRaw)).map
      (fun row => (row.c0.1, row.c1.1, row.c2.1))) =
      some (exactValue (coefficientAt archive001X 0), exactValue (coefficientAt archive001X 1),
        exactValue (coefficientAt archive001X 2)) ∧
    RepresentsReal out (DegreeTwoSignedRow.patchWeight fixtureLengths primaryPatch
      (Supplier.frequency fixtureK firstRaw.mode) (Residual.phaseAngle originalTurns firstRaw.mode)) := by
  refine ⟨archive001_x_words, ?_⟩
  have frequency : decodedMode firstFrequency = Supplier.frequency fixtureK firstRaw.mode := by
    funext i
    fin_cases i <;> decide +kernel
  rw [← frequency, Residual.phaseAngle]
  exact primary_weight_successful .Positive firstFrequency original
    (∑ i, (firstRaw.mode i : ℝ) * originalTurns i) piWords
    pi_words_enclose.1 pi_words_enclose.2 sincSuccess midpoint actual

end
end Navier.Stokes3PatchWeightCapture

/-- info: 'Navier.Stokes3PatchWeightCapture.archive001_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3PatchWeightCapture.archive001_contact
