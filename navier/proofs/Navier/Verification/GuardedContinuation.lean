import Navier.EpisodeProducerSource.Funs
import Navier.Arithmetic.GuardedInterval

/-! Value custody and six-loan transport of the actual owned guarded continuation.

These results invert normal returns of the emitted constructors and methods.
They do not certify arbitrary erased Lean checkpoints: a paid manifest prefix
must be derived from the Rust factories and prior successful resumes. Likewise,
the Ready capture call below still needs geometry/history copy fidelity and the
factory-derived inherited-radius association before it certifies source evidence.
Native effects, exclusivity and Drop remain source/native obligations.
-/

namespace Navier.Verification.GuardedContinuation

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic.GuardedInterval (restoredBorrowedFields stagedView)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem bind_returned {α β : Type} (first : Result α) (next : α → Result β)
    (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

abbrev AnalysisReturned := core.result.Result PendingGuardedDelay GuardedAnalysisRefusal

/-- The six loan fields are native state, success allowance and four ledger values. -/
def restorePending (original : PendingGuardedDelay) (supplied : StagedEpisodeDelay) :
    PendingGuardedDelay :=
  { original with staged := restoredBorrowedFields original.staged supplied }

private theorem restored_self (staged : StagedEpisodeDelay) :
    restoredBorrowedFields staged staged = staged := by
  cases staged with
  | mk prepared radius elapsed ordinal packet next source snapshot =>
    cases prepared with
    | mk prepared assessment => cases prepared; rfl

theorem restorePending_self (original : PendingGuardedDelay) :
    restorePending original original.staged = original := by
  cases original
  simp! only [restorePending, restored_self]

/-- A returned replacement transports loans only through its matching variant. -/
def replacementBackward (original : PendingGuardedDelay) (returned : AnalysisReturned) :
    AnalysisReturned → PendingGuardedDelay :=
  match returned with
  | .Ok _ => fun argument => match argument with
    | .Ok supplied => restorePending original supplied.staged
    | .Err _ => original
  | .Err _ => fun argument => match argument with
    | .Err supplied => restorePending original supplied.pending.staged
    | .Ok _ => original

def progressStaged : GuardedDelayProgress → StagedEpisodeDelay
  | .Ready prepared => prepared.staged
  | .Pending pending => pending.staged

/-- Ready and Pending continuations accept their respective six-loan payloads. -/
def resumeBackward (original : PendingGuardedDelay) (returned : GuardedDelayProgress) :
    GuardedDelayProgress → PendingGuardedDelay :=
  match returned with
  | .Ready _ => fun argument => match argument with
    | .Ready supplied => restorePending original supplied.staged
    | .Pending _ => original
  | .Pending _ => fun argument => match argument with
    | .Pending supplied => restorePending original supplied.staged
    | .Ready _ => original

/-- The immutable candidate, acceptance, assessment and saved views never enter the loans. -/
theorem restorePending_immutable (original : PendingGuardedDelay) (supplied : StagedEpisodeDelay) :
    (restorePending original supplied).staged.prepared.prepared.candidate =
      original.staged.prepared.prepared.candidate ∧
    (restorePending original supplied).staged.prepared.prepared.acceptance =
      original.staged.prepared.prepared.acceptance ∧
    (restorePending original supplied).staged.prepared.assessment = original.staged.prepared.assessment ∧
    (restorePending original supplied).staged.next = original.staged.next ∧
    (restorePending original supplied).staged.source = original.staged.source ∧
    (restorePending original supplied).staged.snapshot = original.staged.snapshot ∧
    (restorePending original supplied).manifest = original.manifest ∧
    (restorePending original supplied).request = original.request ∧
    (restorePending original supplied).phase = original.phase := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem restorePending_six_loans (original : PendingGuardedDelay) (supplied : StagedEpisodeDelay) :
    (restorePending original supplied).staged.prepared.prepared.state = supplied.prepared.prepared.state ∧
    (restorePending original supplied).staged.prepared.prepared.remaining = supplied.prepared.prepared.remaining ∧
    (restorePending original supplied).staged.radius = supplied.radius ∧
    (restorePending original supplied).staged.elapsed = supplied.elapsed ∧
    (restorePending original supplied).staged.ordinal = supplied.ordinal ∧
    (restorePending original supplied).staged.packet = supplied.packet := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual constructor retains the complete staged value and starts NeedsAnalysis. -/
theorem pending_from_staged_custody (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay)
    (back : PendingGuardedDelay → StagedEpisodeDelay)
    (actual : PendingGuardedDelay.from_staged staged manifest request = ok (pending, back)) :
    pending = ⟨staged, manifest, request, .NeedsAnalysis⟩ ∧
    (∀ supplied, back supplied = restoredBorrowedFields staged supplied.staged) ∧
    back pending = staged := by
  simp! only [PendingGuardedDelay.from_staged, Result.ok.injEq, Prod.mk.injEq] at actual
  rcases actual with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro supplied
    cases supplied with
    | mk supplied manifest request phase =>
      cases supplied with
      | mk supplied radius elapsed ordinal packet next source snapshot =>
        cases supplied with
        | mk supplied assessment => cases supplied; rfl
  · cases staged with
    | mk prepared radius elapsed ordinal packet next source snapshot =>
      cases prepared with
      | mk prepared assessment => cases prepared; rfl

/-- Lifetime erasure leaves the four phase/status mappings as a pure value relation. -/
theorem phase_status_mapping (phase : PendingPhase) :
    PendingPhase.status phase = ok (match phase with
      | .NeedsAnalysis => .NeedsAnalysis
      | .Checked _ (.Unpaid entry) => .NeedsGuardWork entry
      | .Checked _ (.Unresolved entry slab) => .Unresolved entry slab
      | .Checked _ (.GuardRefused entry error) => .GuardRefused entry error) := by
  cases phase with
  | NeedsAnalysis => rfl
  | Checked analysis checkpoint => cases checkpoint <;> rfl

theorem pending_status_forwarding (pending : PendingGuardedDelay) :
    PendingGuardedDelay.status pending = PendingPhase.status pending.phase := rfl

private theorem source_capture (pending : PendingGuardedDelay) :
    IntervalSource.capture pending.staged pending.manifest =
      ok (stagedView pending.staged pending.manifest) := rfl

/-- Every normal replacement has the actual helper result and its reached budgets. -/
theorem replace_analysis_returned (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (returned : AnalysisReturned) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (returned, back, afterPolygon, afterCapture)) :
    ∃ checked : core.result.Result OwnedPolygonBound GuardedAnalysisError,
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (checked, afterPolygon, afterCapture) ∧
      (match checked with
        | .Ok analysis => returned = .Ok { pending with phase := .Checked analysis (.Unpaid 0#usize) }
        | .Err error => returned = .Err ⟨pending, error⟩) ∧
      back = replacementBackward pending returned := by
  simp! only [PendingGuardedDelay.replace_analysis, source_capture, bind_tc_ok] at actual
  obtain ⟨checked, called, actual⟩ := bind_returned _ _ _ actual
  rcases checked with ⟨checked, reachedPolygon, reachedCapture⟩
  cases checked with
  | Ok analysis =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨.Ok analysis, called, rfl, ?_⟩
    funext argument
    cases argument with
    | Err error => simp! only [replacementBackward, restorePending, restored_self]
    | Ok supplied =>
      cases supplied with
      | mk supplied manifest request phase =>
        cases supplied with
        | mk supplied radius elapsed ordinal packet next source snapshot =>
          cases supplied with
          | mk supplied assessment => cases supplied; rfl
  | Err error =>
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨.Err error, called, rfl, ?_⟩
    funext argument
    cases argument with
    | Ok supplied => simp! only [replacementBackward, restorePending, restored_self]
    | Err supplied =>
      cases supplied with
      | mk supplied error =>
        cases supplied with
        | mk supplied manifest request phase =>
          cases supplied with
          | mk supplied radius elapsed ordinal packet next source snapshot =>
            cases supplied with
            | mk supplied assessment => cases supplied; rfl

/-- Refusal retains the original analysis/cursor as part of the complete original Pending. -/
theorem replace_refusal_custody (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (refusal : GuardedAnalysisRefusal) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Err refusal, back, afterPolygon, afterCapture)) :
    refusal.pending = pending ∧ back (.Err refusal) = pending ∧
    back = replacementBackward pending (.Err refusal) ∧
    IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
      slabs polygon capture = ok (.Err refusal.error, afterPolygon, afterCapture) := by
  obtain ⟨checked, called, same, backward⟩ :=
    replace_analysis_returned pending slabs polygon afterPolygon capture afterCapture (.Err refusal) back actual
  cases checked with
  | Ok analysis => cases same
  | Err error =>
    cases same
    exact ⟨rfl, by rw [backward]; exact restorePending_self pending, backward, called⟩

/-- Success changes only the phase and resets the new analysis to the unpaid first entry. -/
theorem replace_success_custody (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon afterPolygon : PolygonBudget) (capture afterCapture : PolygonCaptureBudget)
    (replaced : PendingGuardedDelay) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (.Ok replaced, back, afterPolygon, afterCapture)) :
    ∃ analysis : OwnedPolygonBound,
      IntervalSource.check_owned_analysis (stagedView pending.staged pending.manifest)
        slabs polygon capture = ok (.Ok analysis, afterPolygon, afterCapture) ∧
      replaced = { pending with phase := .Checked analysis (.Unpaid 0#usize) } ∧
      back = replacementBackward pending (.Ok replaced) ∧ back (.Ok replaced) = pending := by
  obtain ⟨checked, called, same, backward⟩ :=
    replace_analysis_returned pending slabs polygon afterPolygon capture afterCapture (.Ok replaced) back actual
  cases checked with
  | Err error => cases same
  | Ok analysis =>
    simp! only [core.result.Result.Ok.injEq] at same
    subst replaced
    exact ⟨analysis, called, rfl, backward,
      by rw [backward]; exact restorePending_self pending⟩

/-- Only unpaid checkpoints authorize another guard call. -/
def NoGuardWork : PendingPhase → Prop
  | .NeedsAnalysis => True
  | .Checked _ (.Unpaid _) => False
  | .Checked _ (.Unresolved _ _) => True
  | .Checked _ (.GuardRefused _ _) => True

/-- All returned variants retain the staged owner; Pending also retains the policy/request. -/
structure ResumeCustody (original : PendingGuardedDelay) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay) : Prop where
  staged : progressStaged returned = original.staged
  pending_fields : ∀ pending, returned = .Pending pending →
    pending.manifest = original.manifest ∧ pending.request = original.request
  backward : back = resumeBackward original returned

theorem resumeBackward_roundtrip (original : PendingGuardedDelay) (returned : GuardedDelayProgress)
    (same : progressStaged returned = original.staged) :
    resumeBackward original returned returned = original := by
  cases returned <;> simp! only [progressStaged] at same
  all_goals simp! only [resumeBackward, same, restorePending_self]

/-- Normal resume has the same candidate/source and the exact variant-sensitive loan continuation. -/
theorem resume_returned_custody (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    ResumeCustody pending returned back ∧ back returned = pending := by
  have custody : ResumeCustody pending returned back := by
    cases phase : pending.phase with
    | NeedsAnalysis =>
      simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, ?_, ?_⟩
      · intro supplied same
        cases same
        exact ⟨rfl, rfl⟩
      · rw [← phase]
        funext argument
        cases argument with
        | Ready supplied =>
          change restorePending pending pending.staged = pending
          exact restorePending_self pending
        | Pending supplied =>
          cases supplied with
          | mk supplied manifest request phase =>
            cases supplied with
            | mk supplied radius elapsed ordinal packet next source snapshot =>
              cases supplied with
              | mk supplied assessment => cases supplied; rfl
    | Checked analysis checkpoint =>
      cases checkpoint with
      | Unpaid entry =>
        simp! only [PendingGuardedDelay.resume, phase] at actual
        obtain ⟨checked, called, actual⟩ := bind_returned _ _ _ actual
        rcases checked with ⟨checked, reachedBudget⟩
        cases checked with
        | Ok done =>
          obtain ⟨interval, captured, actual⟩ := bind_returned _ _ _ actual
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          rcases actual with ⟨rfl, rfl, rfl⟩
          refine ⟨rfl, ?_, ?_⟩
          · intro supplied same
            cases same
          · rw [← phase]
            funext argument
            cases argument with
            | Pending supplied =>
              change restorePending pending pending.staged = pending
              exact restorePending_self pending
            | Ready supplied =>
              cases supplied with
              | mk supplied interval =>
                cases supplied with
                | mk supplied radius elapsed ordinal packet next source snapshot =>
                  cases supplied with
                  | mk supplied assessment => cases supplied; rfl
        | Err error =>
          cases error with
          | Unresolved stopped slab =>
            simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
            rcases actual with ⟨rfl, rfl, rfl⟩
            refine ⟨rfl, ?_, ?_⟩
            · intro supplied same
              cases same
              exact ⟨rfl, rfl⟩
            · rw [← phase]
              funext argument
              cases argument with
              | Ready supplied =>
                change restorePending pending pending.staged = pending
                exact restorePending_self pending
              | Pending supplied =>
                cases supplied with
                | mk supplied manifest request phase =>
                  cases supplied with
                  | mk supplied radius elapsed ordinal packet next source snapshot =>
                    cases supplied with
                    | mk supplied assessment => cases supplied; rfl
          | Guard stopped error =>
            cases error <;>
              simp! only [Result.ok.injEq, Prod.mk.injEq] at actual <;>
              rcases actual with ⟨rfl, rfl, rfl⟩ <;>
              refine ⟨rfl, ?_, ?_⟩
            all_goals
              first
              | (intro supplied same; cases same; exact ⟨rfl, rfl⟩)
              | (rw [← phase]
                 funext argument
                 cases argument with
                 | Ready supplied =>
                   change restorePending pending pending.staged = pending
                   exact restorePending_self pending
                 | Pending supplied =>
                   cases supplied with
                   | mk supplied manifest request phase =>
                     cases supplied with
                     | mk supplied radius elapsed ordinal packet next source snapshot =>
                       cases supplied with
                       | mk supplied assessment => cases supplied; rfl)
      | Unresolved entry slab =>
        simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, ?_, ?_⟩
        · intro supplied same
          cases same
          exact ⟨rfl, rfl⟩
        · rw [← phase]
          funext argument
          cases argument with
          | Ready supplied =>
            change restorePending pending pending.staged = pending
            exact restorePending_self pending
          | Pending supplied =>
            cases supplied with
            | mk supplied manifest request phase =>
              cases supplied with
              | mk supplied radius elapsed ordinal packet next source snapshot =>
                cases supplied with
                | mk supplied assessment => cases supplied; rfl
      | GuardRefused entry error =>
        simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨rfl, rfl, rfl⟩
        refine ⟨rfl, ?_, ?_⟩
        · intro supplied same
          cases same
          exact ⟨rfl, rfl⟩
        · rw [← phase]
          funext argument
          cases argument with
          | Ready supplied =>
            change restorePending pending pending.staged = pending
            exact restorePending_self pending
          | Pending supplied =>
            cases supplied with
            | mk supplied manifest request phase =>
              cases supplied with
              | mk supplied radius elapsed ordinal packet next source snapshot =>
                cases supplied with
                | mk supplied assessment => cases supplied; rfl
  exact ⟨custody, by rw [custody.backward]; exact resumeBackward_roundtrip pending returned custody.staged⟩

/-- NeedsAnalysis and already paid stopping phases return the entire Pending and budget unchanged. -/
theorem resume_no_guard_work (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay) (idle : NoGuardWork pending.phase)
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, afterBudget)) :
    returned = .Pending pending ∧ afterBudget = budget ∧
      back = resumeBackward pending (.Pending pending) ∧ back returned = pending := by
  obtain ⟨custody, roundtrip⟩ := resume_returned_custody pending budget afterBudget returned back actual
  have unchanged : returned = .Pending pending ∧ afterBudget = budget := by
    cases phase : pending.phase with
    | NeedsAnalysis =>
      simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
      exact ⟨actual.1.symm, actual.2.2.symm⟩
    | Checked analysis checkpoint =>
      cases checkpoint with
      | Unpaid entry => simp! only [phase, NoGuardWork] at idle
      | Unresolved entry slab =>
        simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
        exact ⟨actual.1.symm, actual.2.2.symm⟩
      | GuardRefused entry error =>
        simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
        exact ⟨actual.1.symm, actual.2.2.symm⟩
  exact ⟨unchanged.1, unchanged.2, by rw [← unchanged.1]; exact custody.backward, roundtrip⟩

/-- Ready carries the same staged owner and witnesses the actual suffix and capture calls.
The witness is not a proof that an arbitrary starting checkpoint had a valid paid prefix. -/
theorem resume_ready_custody (pending : PendingGuardedDelay)
    (budget afterBudget : CellGuardBudget) (prepared : PreparedGuardedDelay)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    prepared.staged = pending.staged ∧ back (.Ready prepared) = pending ∧
    ∃ analysis entry,
      pending.phase = .Checked analysis (.Unpaid entry) ∧
      Manifest.check_owned_from pending.manifest entry analysis budget = ok (.Ok (), afterBudget) ∧
      GuardedInterval.capture_owned pending.staged pending.manifest analysis = ok prepared.interval := by
  obtain ⟨custody, roundtrip⟩ := resume_returned_custody pending budget afterBudget (.Ready prepared) back actual
  refine ⟨custody.staged, roundtrip, ?_⟩
  cases phase : pending.phase with
  | NeedsAnalysis =>
    simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
    cases actual.1
  | Checked analysis checkpoint =>
    cases checkpoint with
    | Unresolved entry slab =>
      simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
      cases actual.1
    | GuardRefused entry error =>
      simp! only [PendingGuardedDelay.resume, phase, Result.ok.injEq, Prod.mk.injEq] at actual
      cases actual.1
    | Unpaid entry =>
      simp! only [PendingGuardedDelay.resume, phase] at actual
      obtain ⟨checked, called, actual⟩ := bind_returned _ _ _ actual
      rcases checked with ⟨checked, reachedBudget⟩
      cases checked with
      | Ok done =>
        obtain ⟨interval, captured, actual⟩ := bind_returned _ _ _ actual
        simp! only [Result.ok.injEq, Prod.mk.injEq, GuardedDelayProgress.Ready.injEq] at actual
        rcases actual with ⟨same, backward, rfl⟩
        cases done
        have sameInterval : interval = prepared.interval :=
          congrArg (fun value : PreparedGuardedDelay => value.interval) same
        rw [sameInterval] at captured
        exact ⟨analysis, entry, rfl, called, captured⟩
      | Err error =>
        cases error with
        | Unresolved stopped slab =>
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          cases actual.1
        | Guard stopped error =>
          cases error <;> simp! only [Result.ok.injEq, Prod.mk.injEq] at actual <;> cases actual.1

/-- The stopping error's checkpoint records whether its entry was paid. -/
def stoppingCheckpoint : ManifestCheckError → ManifestCheckpoint
  | .Unresolved entry slab => .Unresolved entry slab
  | .Guard entry .Exhausted => .Unpaid entry
  | .Guard entry error => .GuardRefused entry error

/-- An unpaid normal stop keeps the analysis and records the exact reached helper error/budget. -/
theorem resume_unpaid_pending_custody (pending resumed : PendingGuardedDelay)
    (analysis : OwnedPolygonBound) (entry : Std.Usize) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (phase : pending.phase = .Checked analysis (.Unpaid entry))
    (actual : PendingGuardedDelay.resume pending budget = ok (.Pending resumed, back, afterBudget)) :
    ∃ error : ManifestCheckError,
      Manifest.check_owned_from pending.manifest entry analysis budget = ok (.Err error, afterBudget) ∧
      resumed = { pending with phase := .Checked analysis (stoppingCheckpoint error) } := by
  simp! only [PendingGuardedDelay.resume, phase] at actual
  obtain ⟨checked, called, actual⟩ := bind_returned _ _ _ actual
  rcases checked with ⟨checked, reachedBudget⟩
  cases checked with
  | Ok done =>
    obtain ⟨interval, captured, actual⟩ := bind_returned _ _ _ actual
    simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
    cases actual.1
  | Err error =>
    cases error with
    | Unresolved stopped slab =>
      simp! only [Result.ok.injEq, Prod.mk.injEq, GuardedDelayProgress.Pending.injEq] at actual
      rcases actual with ⟨same, backward, rfl⟩
      exact ⟨.Unresolved stopped slab, called, same.symm⟩
    | Guard stopped error =>
      cases error <;>
        simp! only [Result.ok.injEq, Prod.mk.injEq, GuardedDelayProgress.Pending.injEq] at actual <;>
        rcases actual with ⟨same, backward, rfl⟩ <;>
        exact ⟨_, called, same.symm⟩

end Navier.Verification.GuardedContinuation

/-- info: 'Navier.Verification.GuardedContinuation.restorePending_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.restorePending_self
/-- info: 'Navier.Verification.GuardedContinuation.restorePending_immutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.restorePending_immutable
/-- info: 'Navier.Verification.GuardedContinuation.restorePending_six_loans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.restorePending_six_loans
/-- info: 'Navier.Verification.GuardedContinuation.pending_from_staged_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.pending_from_staged_custody
/-- info: 'Navier.Verification.GuardedContinuation.phase_status_mapping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.phase_status_mapping
/-- info: 'Navier.Verification.GuardedContinuation.pending_status_forwarding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.pending_status_forwarding
/-- info: 'Navier.Verification.GuardedContinuation.replace_analysis_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.replace_analysis_returned
/-- info: 'Navier.Verification.GuardedContinuation.replace_refusal_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.replace_refusal_custody
/-- info: 'Navier.Verification.GuardedContinuation.replace_success_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.replace_success_custody
/-- info: 'Navier.Verification.GuardedContinuation.resumeBackward_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.resumeBackward_roundtrip
/-- info: 'Navier.Verification.GuardedContinuation.resume_returned_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.resume_returned_custody
/-- info: 'Navier.Verification.GuardedContinuation.resume_no_guard_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.resume_no_guard_work
/-- info: 'Navier.Verification.GuardedContinuation.resume_ready_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.resume_ready_custody
/-- info: 'Navier.Verification.GuardedContinuation.resume_unpaid_pending_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedContinuation.resume_unpaid_pending_custody
