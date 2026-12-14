import Navier.Stokes3OriginalPhasesCapture.Funs
import Navier.Stokes3OriginalPhasesCapture.IdentityPrefix
import Navier.Stokes3RawPhaseWordCapture.Source

/-! The emitted phase reader, its borrowed owner and the actual phase-word consumer. -/

namespace Navier.Stokes3OriginalPhasesCapture

open Aeneas Aeneas.Std Result
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3 TerminalMode3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.stress.patch.initial_pressure (InitialSineMode3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.observation.row (problem_phases)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3 PatchOrientation3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row.reference_normal (patch_weight)
open NavierStokes3RawPhaseWordCapture.cartesian.stokes3.certificate.observation.row (raw_phase_word)
open Navier.Stokes3RawPhaseWordCapture (Raw primaryPhases rawMode primary_weight_of_raw_variant)
open Navier.Stokes3MidpointWordCapture (Frequency useCapturedMidpoint)
open Navier.Stokes3PatchWeightCapture (primaryWords SincSuccess decodedMode)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt read_call mapArray map_read)
open Navier.FreeSurface.PhaseSource (arrayWord)
open Navier.Stokes3SignedNormalCapture (PhaseWords)
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal (primaryPatch)
open Navier.Stokes3PiPilot (Q48Contains)
open Navier.XPatchPressureScanCapture (RepresentsReal)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

noncomputable section

abbrev Turns := Array RationalTurn3 3#usize

def phaseAt (problem : TerminalProblem3) (i : Fin 3) : RationalTurn3 :=
  (readAt problem.modes i).sine.phase

def storedPhases (problem : TerminalProblem3) : Turns :=
  Array.make 3#usize [phaseAt problem 0, phaseAt problem 1, phaseAt problem 2]

private theorem stored_phase_at (problem : TerminalProblem3) (i : Fin 3) :
    readAt (storedPhases problem) i = phaseAt problem i := by
  fin_cases i <;> rfl

/-- The new fixed-size selector and the archived ordered map read the same slots. -/
theorem stored_phases_map (problem : TerminalProblem3) :
    storedPhases problem = mapArray (fun mode : TerminalMode3 => mode.sine.phase) problem.modes := by
  apply Subtype.ext
  apply List.ext_getElem
  · exact (storedPhases problem).property.trans (mapArray _ problem.modes).property.symm
  · intro j hj hk
    let i : Fin 3 := ⟨j, by rw [(storedPhases problem).property] at hj; exact hj⟩
    change readAt (storedPhases problem) i = readAt (mapArray _ problem.modes) i
    rw [map_read]
    exact stored_phase_at problem i

/-- Actual success of the new source reader is the ordered copy of the original
phase words from the same problem, through all three emitted accessors. -/
theorem phase_reader_source (problem : TerminalProblem3) :
    problem_phases problem = ok (storedPhases problem) := by
  have first : Array.index_usize problem.modes 0#usize = ok (readAt problem.modes (0 : Fin 3)) := read_call _ _ (by decide)
  have second : Array.index_usize problem.modes 1#usize = ok (readAt problem.modes (1 : Fin 3)) := read_call _ _ (by decide)
  have third : Array.index_usize problem.modes 2#usize = ok (readAt problem.modes (2 : Fin 3)) := read_call _ _ (by decide)
  simp only [problem_phases, TerminalProblem3.impl.modes, TerminalMode3.impl.sine, InitialSineMode3.impl.phase,
    first, second, third, bind_tc_ok, storedPhases, phaseAt]

/-- The native `ProblemId::as_bytes` slice, viewed as natural byte values. -/
def problemIdBytes (problem : TerminalProblem3) : Bytes :=
  (problem.id.bytes.val.take problem.id.len.val).map UScalar.val

/-- Native encoder correspondence for this very problem. `len` is admitted
by the native ID owner. The phase codes track the same stored sine slots. -/
def StoredProblemEncoding (problem : TerminalProblem3) : Prop :=
  problem.id.len.val ≤ problem.id.bytes.val.length ∧
  ∃ code : ProblemCode, problemIdBytes problem = code.bytes ∧ StoredPhaseCodes code (storedPhases problem)

/-- The three turn constructor results lie in the original primary problem's
own mode slots. This is the storage obligation of `primary_problem`. -/
structure PrimaryTurnStorage (primary : TerminalProblem3) : Prop where
  first : turnNew 1#u32 7#u32 = ok (.Ok (phaseAt primary 0))
  second : turnNew 2#u32 9#u32 = ok (.Ok (phaseAt primary 1))
  third : turnNew 3#u32 11#u32 = ok (.Ok (phaseAt primary 2))

theorem phases_of_primary_storage (primary : TerminalProblem3) (stored : PrimaryTurnStorage primary) :
    storedPhases primary = primaryPhases :=
  primary_turns_eq _ _ _ stored.first stored.second stored.third

/-- The archived guard compares the complete native ID slices. With the
encoder and construction correspondence, the emitted output is exactly
the three original phase words. -/
theorem archived_phase_reader (problem primary : TerminalProblem3)
    (primaryStorage : PrimaryTurnStorage primary)
    (problemEncoding : StoredProblemEncoding problem) (primaryEncoding : StoredProblemEncoding primary)
    (sameId : problemIdBytes problem = problemIdBytes primary)
    {phases : Turns} (actual : problem_phases problem = ok phases) : phases = primaryPhases := by
  obtain ⟨_, problemCode, encodedProblem, problemFields⟩ := problemEncoding
  obtain ⟨_, primaryCode, encodedPrimary, primaryFields⟩ := primaryEncoding
  have stored := phases_eq_of_id_bytes sameId encodedProblem encodedPrimary problemFields primaryFields
  have read := Result.ok.inj (actual.symm.trans (phase_reader_source problem))
  exact read.trans (stored.trans (phases_of_primary_storage primary primaryStorage))

private def swappedPhases : Turns := Array.make 3#usize [⟨2#u32, 9#u32⟩, ⟨1#u32, 7#u32⟩, ⟨3#u32, 11#u32⟩]

/-- Swapping two original mode phases cannot satisfy the archive's byte identity. -/
theorem archived_phase_reader_no_swap (problem primary : TerminalProblem3)
    (primaryStorage : PrimaryTurnStorage primary)
    (problemEncoding : StoredProblemEncoding problem) (primaryEncoding : StoredProblemEncoding primary)
    (sameId : problemIdBytes problem = problemIdBytes primary) :
    problem_phases problem ≠ ok swappedPhases := by
  intro actual
  have equal := archived_phase_reader problem primary primaryStorage problemEncoding primaryEncoding sameId actual
  have first := congrArg (fun values : Turns => (readAt values (0 : Fin 3)).numerator.val) equal
  exact (by decide : (2 : Nat) ≠ 1) first

/-- The phase array from the archived problem reader is the exact argument
to the captured raw word call. The retained physical frequency is separate. -/
theorem archived_weight_of_phase_reader (calls : NavierStokes3PatchWeightCapture.Calls)
    (problem primary : TerminalProblem3) (primaryStorage : PrimaryTurnStorage primary)
    (problemEncoding : StoredProblemEncoding problem) (primaryEncoding : StoredProblemEncoding primary)
    (sameId : problemIdBytes problem = problemIdBytes primary)
    (orientation : PatchOrientation3) (frequency : Frequency) (raw : Raw)
    (physical : decodedMode frequency = Supplier.frequency Lattice.fixtureK (rawMode raw))
    (pi : PhaseWords) (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (sinc : @SincSuccess (useCapturedMidpoint calls)) {phases : Turns} {original : U64} {out : Enclosure}
    (actualRead : problem_phases problem = ok phases) (actualPhase : raw_phase_word raw phases = ok original)
    (actualWeight : @patch_weight (useCapturedMidpoint calls) (primaryWords orientation) frequency original pi = ok (.Ok out)) :
    RepresentsReal out (DegreeTwoSignedRow.patchWeight Lattice.fixtureLengths primaryPatch
      (Supplier.frequency Lattice.fixtureK (rawMode raw))
      (Residual.phaseAngle (fun j => (PrimarySeeds.turns j : ℝ)) (rawMode raw))) :=
  primary_weight_of_raw_variant calls orientation frequency raw phases
    (archived_phase_reader problem primary primaryStorage problemEncoding primaryEncoding sameId actualRead)
    physical pi piPositive piBracket sinc actualPhase actualWeight

end
end Navier.Stokes3OriginalPhasesCapture

/-- info: 'Navier.Stokes3OriginalPhasesCapture.phase_reader_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.phase_reader_source

/-- info: 'Navier.Stokes3OriginalPhasesCapture.archived_phase_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.archived_phase_reader

/-- info: 'Navier.Stokes3OriginalPhasesCapture.archived_phase_reader_no_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.archived_phase_reader_no_swap

/-- info: 'Navier.Stokes3OriginalPhasesCapture.archived_weight_of_phase_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.archived_weight_of_phase_reader
