import Navier.Stokes3RawPhaseWordCapture.PrimaryModel
import Navier.Stokes3RawPhaseWordCapture.Funs

/-! Source proof for the private fixed-range alternative to the native zip/fold. -/

namespace Navier.Stokes3RawPhaseWordCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierStokes3RawPhaseWordCapture.cartesian.stokes3.certificate.observation.row (word raw_phase_word raw_phase_word_loop)
open NavierStokes3RawPhaseWordCapture.cartesian.stokes3.stress.patch (RationalTurn3)
open NavierStokes3RawPhaseWordCapture.cartesian.stokes3.stress.patch.geometry
open Navier.Stokes3MidpointWordCapture (Displaced Frequency primary_midpoint_success useCapturedMidpoint)
open Navier.Stokes3PatchWeightCapture (primaryWords MidpointSuccessX SincSuccess decodedMode primary_weight_successful)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (PatchOrientation3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.certificate.observation.row.reference_normal (patch_weight)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (read_call)
open Navier.FreeSurface.PhaseSource (arrayWord)
open Navier.Stokes3SignedNormalCapture (PhaseWords)
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal (primaryPatch)
open Navier.Stokes3PiPilot (word_modular_floor Q48Contains)
open Navier.XPatchPressureScanCapture (RepresentsReal)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

noncomputable section

private abbrev Cursor := core.ops.range.Range Usize
private abbrev cursor (start : Usize) : Cursor := ⟨start, 3#usize⟩
private abbrev nextRange := core.iter.range.IteratorRange.next core.iter.range.StepUsize
private abbrev widen := core.convert.num.FromI128I32.from
private abbrev widenTurn := core.convert.num.FromU64U32.from
private abbrev addWord := core.num.U64.wrapping_add

private theorem next_active (start next : Usize) (active : start.val < (3#usize).val)
    (advance : next.val = start.val + 1) :
    nextRange (cursor start) = ok (some start, cursor next) := by
  obtain ⟨⟨item, after⟩, called, same, afterStart, afterEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (cursor start) active)
  have equal : after.start = next := UScalar.eq_of_val_eq (afterStart.trans advance.symm)
  have rest : after = cursor next := by cases after; simp_all
  simpa only [same, rest] using called

private theorem next_done : nextRange (cursor 3#usize) = ok (none, cursor 3#usize) := by
  obtain ⟨⟨item, after⟩, called, empty, same⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec (cursor 3#usize) (by decide))
  simpa only [empty, same] using called

private theorem unroll (iter : Cursor) (raw : Raw) (turn : U64) :
    raw_phase_word_loop iter raw primaryPhases turn =
      match raw_phase_word_loop.body raw primaryPhases iter turn with
      | .ok (.cont (next, accumulated)) => raw_phase_word_loop next raw primaryPhases accumulated
      | .ok (.done returned) => ok returned
      | .fail error => .fail error
      | .div => .div := by
  unfold raw_phase_word_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases raw_phase_word_loop.body raw primaryPhases iter turn with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state =>
      rcases state with ⟨next, accumulated⟩
      rfl

private theorem step (raw : Raw) (start next : Usize) (indexWord : I32)
    (phase : RationalTurn3) (turn term : U64)
    (advance : nextRange (cursor start) = ok (some start, cursor next))
    (readRaw : Array.index_usize raw start = ok indexWord)
    (readPhase : Array.index_usize primaryPhases start = ok phase)
    (called : word (widen indexWord) (widenTurn phase.numerator) (widenTurn phase.denominator) = ok term) :
    raw_phase_word_loop.body raw primaryPhases (cursor start) turn =
      ok (.cont (cursor next, addWord turn term)) := by
  simp! only [raw_phase_word_loop.body, advance, bind_tc_ok, readRaw, readPhase, lift,
    RationalTurn3.numerator, RationalTurn3.denominator, called]

private theorem wrap_zero (term : U64) : addWord 0#u64 term = term := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.wrapping_add_val_eq, show (0#u64).val = 0 by decide, zero_add]
  apply Nat.mod_eq_of_lt
  simpa [UScalar.size_UScalarTyU64, U64.size, U64.numBits, UScalarTy.numBits] using term.lt_succ_max

/-- The emitted fixed-range variant reads all three original raw components
and the corresponding original seed phases, in native slot order. -/
theorem primary_raw_variant_source (raw : Raw) :
    raw_phase_word raw primaryPhases = primaryRawWords raw := by
  have read0 : Array.index_usize raw 0#usize = ok (rawAt raw 0) := read_call _ _ (by decide)
  have read1 : Array.index_usize raw 1#usize = ok (rawAt raw 1) := read_call _ _ (by decide)
  have read2 : Array.index_usize raw 2#usize = ok (rawAt raw 2) := read_call _ _ (by decide)
  have phase0 : Array.index_usize primaryPhases 0#usize = ok ⟨1#u32, 7#u32⟩ := rfl
  have phase1 : Array.index_usize primaryPhases 1#usize = ok ⟨2#u32, 9#u32⟩ := rfl
  have phase2 : Array.index_usize primaryPhases 2#usize = ok ⟨3#u32, 11#u32⟩ := rfl
  obtain ⟨a, first, _⟩ := word_modular_floor (widen (rawAt raw 0)) 1#u64 7#u64 (by decide)
  obtain ⟨b, second, _⟩ := word_modular_floor (widen (rawAt raw 1)) 2#u64 9#u64 (by decide)
  obtain ⟨c, third, _⟩ := word_modular_floor (widen (rawAt raw 2)) 3#u64 11#u64 (by decide)
  have step0 := step raw 0#usize 1#usize (rawAt raw 0) ⟨1#u32, 7#u32⟩ 0#u64 a
    (next_active 0#usize 1#usize (by decide) (by decide)) read0 phase0 first
  have step1 := step raw 1#usize 2#usize (rawAt raw 1) ⟨2#u32, 9#u32⟩ a b
    (next_active 1#usize 2#usize (by decide) (by decide)) read1 phase1 second
  have step2 := step raw 2#usize 3#usize (rawAt raw 2) ⟨3#u32, 11#u32⟩ (addWord a b) c
    (next_active 2#usize 3#usize (by decide) (by decide)) read2 phase2 third
  let out := addWord (addWord a b) c
  have finish : raw_phase_word_loop.body raw primaryPhases (cursor 3#usize) out = ok (.done out) := by
    simp only [raw_phase_word_loop.body, next_done, bind_tc_ok]
    rfl
  have model : primaryRawWords raw = ok out := by
    simp only [primaryRawWords, first, second, third, bind_tc_ok, out]
  rw [model]
  change raw_phase_word_loop (cursor 0#usize) raw primaryPhases 0#u64 = ok out
  rw [unroll (cursor 0#usize) raw 0#u64, step0, wrap_zero]
  dsimp only
  rw [unroll (cursor 1#usize) raw a, step1]
  dsimp only
  rw [unroll (cursor 2#usize) raw (addWord a b), step2]
  dsimp only
  rw [unroll (cursor 3#usize) raw out, finish]

theorem primary_raw_variant_displaced (raw : Raw) {out : U64}
    (actual : raw_phase_word raw primaryPhases = ok out) : Displaced 3 out (primaryTurn raw) :=
  primary_raw_words_displaced raw ((primary_raw_variant_source raw).symm.trans actual)

/-- The original phase-reader custody remains an equality to the primary
mode words. The row supplies its separate retained physical frequency. -/
theorem primary_midpoint_of_raw_variant (calls : NavierStokes3PatchWeightCapture.Calls)
    (orientation : PatchOrientation3) (frequency : Frequency) (raw : Raw)
    (phases : Array RationalTurn3 3#usize) (phaseWords : phases = primaryPhases) {original : U64}
    (actual : raw_phase_word raw phases = ok original) :
    @MidpointSuccessX (useCapturedMidpoint calls) (primaryWords orientation) frequency original (primaryTurn raw) := by
  subst phases
  exact primary_midpoint_success calls orientation frequency original _ (primary_raw_variant_displaced raw actual)

/-- The checked phase word and retained physical frequency supply the same
analytic weight on every row. The native mode reader, row association and
successful sinc call keep their own source interfaces. -/
theorem primary_weight_of_raw_variant (calls : NavierStokes3PatchWeightCapture.Calls)
    (orientation : PatchOrientation3) (frequency : Frequency) (raw : Raw)
    (phases : Array RationalTurn3 3#usize) (phaseWords : phases = primaryPhases)
    (physical : decodedMode frequency = Supplier.frequency Lattice.fixtureK (rawMode raw))
    (pi : PhaseWords) (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (sinc : @SincSuccess (useCapturedMidpoint calls)) {original : U64} {out : Enclosure}
    (actualPhase : raw_phase_word raw phases = ok original)
    (actualWeight : @patch_weight (useCapturedMidpoint calls) (primaryWords orientation) frequency original pi = ok (.Ok out)) :
    RepresentsReal out (DegreeTwoSignedRow.patchWeight Lattice.fixtureLengths primaryPatch
      (Supplier.frequency Lattice.fixtureK (rawMode raw))
      (Residual.phaseAngle (fun j => (PrimarySeeds.turns j : ℝ)) (rawMode raw))) := by
  rw [← physical]
  exact @primary_weight_successful (useCapturedMidpoint calls) orientation frequency original (primaryTurn raw) pi
    piPositive piBracket sinc (primary_midpoint_of_raw_variant calls orientation frequency raw phases phaseWords actualPhase)
    out actualWeight

end
end Navier.Stokes3RawPhaseWordCapture

/-- info: 'Navier.Stokes3RawPhaseWordCapture.primary_raw_variant_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RawPhaseWordCapture.primary_raw_variant_source

/-- info: 'Navier.Stokes3RawPhaseWordCapture.primary_raw_variant_displaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RawPhaseWordCapture.primary_raw_variant_displaced

/-- info: 'Navier.Stokes3RawPhaseWordCapture.primary_midpoint_of_raw_variant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RawPhaseWordCapture.primary_midpoint_of_raw_variant

/-- info: 'Navier.Stokes3RawPhaseWordCapture.primary_weight_of_raw_variant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RawPhaseWordCapture.primary_weight_of_raw_variant
