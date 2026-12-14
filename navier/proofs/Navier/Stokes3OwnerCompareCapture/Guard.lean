import Navier.Stokes3OwnerCompareCapture.Compare

/-! The archive's first identity guard with the emitted shared-reference comparisons. -/

namespace Navier.Stokes3OwnerCompareCapture

open Aeneas Aeneas.Std Result
open NavierStokes3OwnerCompareCapture (checked_problem_id_ne)
open NavierStokes3OwnerCompareCapture.cartesian.stokes3.certificate.identity (ProblemId)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalProblem3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.observation.row (problem_phases)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate (CertificateRefusal)
open Navier.Stokes3OriginalPhasesCapture (PrimaryTurnStorage Turns problemIdBytes)
open Navier.Stokes3ProblemIdCapture
  (archiveOwnerGuard archive_owner_guard_success CanonicalModeTurns NativeIdWritten idCompare idValues phase_reader_after_owner_guard)
open Navier.Stokes3RawPhaseWordCapture (primaryPhases)

set_option autoImplicit false

private abbrev PrimaryCall := Result (core.result.Result TerminalProblem3 CertificateRefusal)

/-- Keep the original primary call, then the two native `!=` branches. A
surface-owner read is evaluated only after the first comparison accepts. -/
def archiveOwnerGuardWithNativeCompare (problem : TerminalProblem3) (primaryCall : PrimaryCall)
    (surfaceProblemCall : Result ProblemId) : PrimaryCall := do
  let given := problem.id
  let primaryResult ← primaryCall
  match primaryResult with
  | .Err error => ok (.Err error)
  | .Ok primary => do
    let first ← checked_problem_id_ne given primary.id
    if first then ok (.Err .ProblemMismatch) else do
      let related ← surfaceProblemCall
      let second ← checked_problem_id_ne related problem.id
      if second then ok (.Err .ProblemMismatch) else ok (.Ok primary)

private theorem branch_ne {A : Type} (left right : ProblemId) (onMatch onMismatch : Result A) :
    (do let different ← checked_problem_id_ne left right
        if different then onMismatch else onMatch) =
    (do let equal ← idCompare left right
        if equal then onMatch else onMismatch) := by
  rw [native_id_ne]
  simp only [bind_assoc_eq, bind_tc_ok]
  congr 1
  funext equal
  cases equal <;> rfl

theorem guard_with_native_compare (problem : TerminalProblem3) (primaryCall : PrimaryCall)
    (surfaceProblemCall : Result ProblemId) :
    archiveOwnerGuardWithNativeCompare problem primaryCall surfaceProblemCall =
      archiveOwnerGuard problem primaryCall surfaceProblemCall := by
  simp only [archiveOwnerGuardWithNativeCompare, archiveOwnerGuard, branch_ne]
  rfl

theorem native_guard_retains_primary_error (problem : TerminalProblem3) (error : CertificateRefusal)
    (surfaceProblemCall : Result ProblemId) :
    archiveOwnerGuardWithNativeCompare problem (ok (.Err error)) surfaceProblemCall = ok (.Err error) := rfl

/-- A first mismatch returns `ProblemMismatch` even if obtaining the surface
owner would fail or diverge. -/
theorem native_guard_short_circuits (problem primary : TerminalProblem3) (surfaceProblemCall : Result ProblemId)
    (first : checked_problem_id_ne problem.id primary.id = ok true) :
    archiveOwnerGuardWithNativeCompare problem (ok (.Ok primary)) surfaceProblemCall =
      ok (.Err .ProblemMismatch) := by
  simp only [archiveOwnerGuardWithNativeCompare, bind_tc_ok, first, if_true]

theorem native_guard_success (problem : TerminalProblem3) (primaryCall : PrimaryCall)
    (surfaceProblemCall : Result ProblemId) {primary : TerminalProblem3}
    (accepted : archiveOwnerGuardWithNativeCompare problem primaryCall surfaceProblemCall = ok (.Ok primary)) :
    primaryCall = ok (.Ok primary) ∧ problemIdBytes problem = problemIdBytes primary ∧
    ∃ surfaceProblem, surfaceProblemCall = ok surfaceProblem ∧ idValues surfaceProblem = problemIdBytes problem :=
  archive_owner_guard_success problem primaryCall surfaceProblemCall
    ((guard_with_native_compare problem primaryCall surfaceProblemCall).symm.trans accepted)

/-- The phase read sees the same problem whose two emitted owner comparisons
passed. The existing native writer and primary construction premises stay explicit. -/
theorem phase_reader_after_native_compare (problem : TerminalProblem3)
    (primaryCall : PrimaryCall) (surfaceProblemCall : Result ProblemId) {primary : TerminalProblem3}
    (accepted : archiveOwnerGuardWithNativeCompare problem primaryCall surfaceProblemCall = ok (.Ok primary))
    (storage : PrimaryTurnStorage primary) (turns : CanonicalModeTurns problem)
    (problemWritten : NativeIdWritten problem) (primaryWritten : NativeIdWritten primary) {phases : Turns}
    (read : problem_phases problem = ok phases) : phases = primaryPhases :=
  phase_reader_after_owner_guard problem primaryCall surfaceProblemCall
    ((guard_with_native_compare problem primaryCall surfaceProblemCall).symm.trans accepted)
    storage turns problemWritten primaryWritten read

end Navier.Stokes3OwnerCompareCapture

/-- info: 'Navier.Stokes3OwnerCompareCapture.guard_with_native_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.guard_with_native_compare

/-- info: 'Navier.Stokes3OwnerCompareCapture.native_guard_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.native_guard_success

/-- info: 'Navier.Stokes3OwnerCompareCapture.phase_reader_after_native_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OwnerCompareCapture.phase_reader_after_native_compare
