import Navier.Stokes3ProblemIdCapture.Capacity

/-! Source-derived interpretation of the first archived identity guard. -/

namespace Navier.Stokes3ProblemIdCapture

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3OriginalPhasesCapture
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.identity (ProblemId)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate (CertificateRefusal)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 3000000

def idValues (id : ProblemId) : Bytes := (id.bytes.val.take id.len.val).map UScalar.val

/-- The exact range-to array primitive used by `ProblemId::as_bytes`. -/
def idView (id : ProblemId) : Result (Slice U8) :=
  core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
    id.bytes ⟨id.len⟩

theorem id_view_success (id : ProblemId) {read : Slice U8} (actual : idView id = ok read) :
    id.len.val ≤ id.bytes.val.length ∧ read.val = id.bytes.val.take id.len.val := by
  unfold idView at actual
  rw [Array.index_SliceIndexRangeToUsizeSlice] at actual
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at actual
  split at actual
  · rename_i admitted
    have same := Result.ok.inj actual
    subst read
    exact ⟨by exact admitted, by simp [List.slice, Array.to_slice]⟩
  · cases actual

private theorem id_view_exists (id : ProblemId) (admitted : id.len.val ≤ id.bytes.val.length) :
    ∃ read, idView id = ok read := by
  unfold idView
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨read, called, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨id.len⟩ id.bytes.to_slice admitted)
  exact ⟨read, called⟩

/-- `ProblemId::eq` compares the two complete native slice views. The
elementwise equality is the interpretation of Rust's byte slice equality. -/
def idCompare (left right : ProblemId) : Result Bool := do
  let a ← idView left
  let b ← idView right
  ok (decide (a.val = b.val))

theorem id_compare_exact (left right : ProblemId)
    (leftFit : left.len.val ≤ left.bytes.val.length) (rightFit : right.len.val ≤ right.bytes.val.length) :
    idCompare left right = ok (decide (idValues left = idValues right)) := by
  obtain ⟨a, viewA⟩ := id_view_exists left leftFit
  obtain ⟨b, viewB⟩ := id_view_exists right rightFit
  have words : Function.Injective (fun word : U8 => word.val) := fun _ _ => UScalar.eq_of_val_eq
  have same : a.val = b.val ↔ idValues left = idValues right := by
    unfold idValues
    rw [← (id_view_success left viewA).2, ← (id_view_success right viewB).2]
    exact ⟨congrArg _, fun equal => (List.map_injective_iff.mpr words) equal⟩
  simp only [idCompare, viewA, viewB, bind_tc_ok, same]

theorem id_compare_true (left right : ProblemId) (actual : idCompare left right = ok true) :
    idValues left = idValues right := by
  unfold idCompare at actual
  obtain ⟨a, calledA, afterA⟩ := bind_success (idView left) _ _ actual
  obtain ⟨b, calledB, afterB⟩ := bind_success (idView right) _ _ afterA
  have equal := of_decide_eq_true (Result.ok.inj afterB)
  have bytes := congrArg (List.map (fun word : U8 => word.val)) equal
  rw [(id_view_success left calledA).2, (id_view_success right calledB).2] at bytes
  exact bytes

private abbrev PrimaryCall := Result (core.result.Result TerminalProblem3 CertificateRefusal)

/-- The first guard evaluates `primary_problem()?` before either comparison.
On success the proof retains the primary value used by the first comparison. -/
def archiveOwnerGuard (problem : TerminalProblem3) (primaryCall : PrimaryCall)
    (surfaceProblemCall : Result ProblemId) : PrimaryCall := do
  let given := problem.id
  let primaryResult ← primaryCall
  match primaryResult with
  | .Err error => ok (.Err error)
  | .Ok primary => do
    let first ← idCompare given primary.id
    if first then
      let related ← surfaceProblemCall
      let second ← idCompare related problem.id
      if second then ok (.Ok primary) else ok (.Err .ProblemMismatch)
    else ok (.Err .ProblemMismatch)

theorem archive_owner_guard_success (problem : TerminalProblem3) (primaryCall : PrimaryCall)
    (surfaceProblemCall : Result ProblemId) {primary : TerminalProblem3}
    (actual : archiveOwnerGuard problem primaryCall surfaceProblemCall = ok (.Ok primary)) :
    primaryCall = ok (.Ok primary) ∧ problemIdBytes problem = problemIdBytes primary ∧
    ∃ surfaceProblem, surfaceProblemCall = ok surfaceProblem ∧ idValues surfaceProblem = problemIdBytes problem := by
  unfold archiveOwnerGuard at actual
  obtain ⟨outcome, calledPrimary, afterPrimary⟩ := bind_success primaryCall _ _ actual
  cases outcome with
  | Err error => cases afterPrimary
  | Ok stored =>
    obtain ⟨first, tied, afterFirst⟩ := bind_success (idCompare problem.id stored.id) _ _ afterPrimary
    cases first
    case false => cases afterFirst
    case true =>
      obtain ⟨related, readRelated, afterRelated⟩ := bind_success surfaceProblemCall _ _ afterFirst
      obtain ⟨second, joined, afterSecond⟩ := bind_success (idCompare related problem.id) _ _ afterRelated
      cases second
      case false => cases afterSecond
      case true =>
        have same := core.result.Result.Ok.inj (Result.ok.inj afterSecond)
        subst stored
        exact ⟨calledPrimary, id_compare_true problem.id primary.id tied, related, readRelated,
          id_compare_true related problem.id joined⟩

theorem guard_keeps_primary_error (problem : TerminalProblem3) (error : CertificateRefusal)
    (readSurface : Result ProblemId) :
    archiveOwnerGuard problem (ok (.Err error)) readSurface = ok (.Err error) := rfl

theorem guard_short_circuits_wrong_primary (problem primary : TerminalProblem3) (readSurface : Result ProblemId)
    (mismatch : idCompare problem.id primary.id = ok false) :
    archiveOwnerGuard problem (ok (.Ok primary)) readSurface = ok (.Err .ProblemMismatch) := by
  simp only [archiveOwnerGuard, bind_tc_ok, mismatch, Bool.false_eq_true, if_false]

private theorem canonical_turn_of_call (n d : U32) (turn : NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch.RationalTurn3)
    (actual : turnNew n d = ok (.Ok turn)) :
    turn.numerator.val < turn.denominator.val ∧ turn.numerator.val.Coprime turn.denominator.val := by
  have meaning := Navier.XPatchGeometryCapture.turn_success n d turn actual
  exact ⟨meaning.reduced, meaning.lowest.coprime meaning.denominatorPositive⟩

theorem primary_turns_canonical (primary : TerminalProblem3) (storage : PrimaryTurnStorage primary) :
    CanonicalModeTurns primary := by
  intro i
  fin_cases i
  · exact canonical_turn_of_call _ _ _ storage.first
  · exact canonical_turn_of_call _ _ _ storage.second
  · exact canonical_turn_of_call _ _ _ storage.third

/-- Compose the modeled archive guard with the emitted reader. The two
writer receipts and actual primary construction keep their original owners. -/
theorem phase_reader_after_owner_guard (problem : TerminalProblem3)
    (primaryCall : PrimaryCall) (surfaceProblemCall : Result ProblemId) {primary : TerminalProblem3}
    (guard : archiveOwnerGuard problem primaryCall surfaceProblemCall = ok (.Ok primary))
    (storage : PrimaryTurnStorage primary) (turns : CanonicalModeTurns problem)
    (problemWritten : NativeIdWritten problem) (primaryWritten : NativeIdWritten primary) {phases : Turns}
    (read : NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.observation.row.problem_phases problem = ok phases) :
    phases = Navier.Stokes3RawPhaseWordCapture.primaryPhases := by
  have identity := archive_owner_guard_success problem primaryCall surfaceProblemCall guard
  exact archived_phase_reader problem primary storage (stored_problem_encoding problem turns problemWritten)
    (stored_problem_encoding primary (primary_turns_canonical primary storage) primaryWritten) identity.2.1 read

end Navier.Stokes3ProblemIdCapture

/-- info: 'Navier.Stokes3ProblemIdCapture.archive_owner_guard_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.archive_owner_guard_success

/-- info: 'Navier.Stokes3ProblemIdCapture.phase_reader_after_owner_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.phase_reader_after_owner_guard
