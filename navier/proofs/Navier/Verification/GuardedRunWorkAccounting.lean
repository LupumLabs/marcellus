import Navier.Verification.GuardedContinuationInvariant

/-! Local debits of the actual helpers, independent of caller budget renewal. -/
namespace Navier.Verification.GuardedRunWorkAccounting

open Aeneas Aeneas.Std Result WP
open NavierEpisodeProducerSource
open hybrid hybrid.endpoint hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedContinuation
open Navier.Verification.GuardedContinuationInvariant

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

private theorem polygon_work_bound (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (returned : core.result.Result PolygonBound PolygonError)
    (actual : Periodic.polygon model slabs inherited budget = ok (returned, updated)) :
    updated.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - updated.remaining.val ≤ 1 := by
  have called := (OwnedPolygonBridge.polygon_agrees model slabs inherited budget).symm.trans actual
  have paid := PolygonConstruction.retained_debit model slabs inherited budget updated returned
    (by simpa only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon]
      using called)
  by_cases empty : budget.remaining = 0#usize
  · simp only [if_pos empty] at paid
    rw [paid.2]
    omega
  · have debit : updated.remaining.val + 1 = budget.remaining.val := by
      simpa only [if_neg empty, PolygonConstructionAdmission.Paid] using paid
    omega

private theorem capture_charge_work_bound (budget updated : PolygonCaptureBudget)
    (returned : core.result.Result Unit PolygonCaptureError)
    (actual : PolygonCaptureBudget.charge budget = ok (returned, updated)) :
    updated.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - updated.remaining.val ≤ 1 := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [PolygonCaptureBudget.charge, if_pos empty, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl⟩
    omega
  · obtain ⟨remaining, subtracted, arithmetic⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
    have debit : remaining.val + 1 = budget.remaining.val := by scalar_tac
    simp only [PolygonCaptureBudget.charge, if_neg empty, subtracted, bind_tc_ok,
      Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl⟩
    change remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - remaining.val ≤ 1
    omega

private theorem capture_work_bound (bound : PolygonBound) (budget updated : PolygonCaptureBudget)
    (returned : core.result.Result OwnedPolygonBound PolygonCaptureError)
    (actual : PolygonBound.capture bound budget = ok (returned, updated)) :
    updated.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - updated.remaining.val ≤ 1 := by
  unfold PolygonBound.capture at actual
  obtain ⟨charged, charge_call, actual⟩ := bind_returned _ _ _ actual
  rcases charged with ⟨charged, reached⟩
  have debit := capture_charge_work_bound budget reached charged charge_call
  cases charged with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl⟩
    exact debit
  | Ok done =>
    cases done
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at actual
    obtain ⟨geometry, _, actual⟩ := bind_returned _ _ _ actual
    obtain ⟨owned, _, actual⟩ := bind_returned _ _ _ actual
    simp only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl⟩
    exact debit

private theorem checker_work_bound (view : IntervalSource) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget)
    (returned : core.result.Result OwnedPolygonBound GuardedAnalysisError)
    (actual : IntervalSource.check_owned_analysis view slabs polygon capture = ok (returned, updated, final)) :
    updated.remaining.val ≤ polygon.remaining.val ∧ polygon.remaining.val - updated.remaining.val ≤ 1 ∧
      final.remaining.val ≤ capture.remaining.val ∧ capture.remaining.val - final.remaining.val ≤ 1 := by
  unfold IntervalSource.check_owned_analysis at actual
  obtain ⟨audit, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨words, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨source, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨right_option, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨right, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨left_option, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨left, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨slice, _, actual⟩ := bind_returned _ _ _ actual
  obtain ⟨operator, _, actual⟩ := bind_returned _ _ _ actual
  cases operator with
  | Err error =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at actual
    rcases actual with ⟨_, rfl, rfl⟩
    omega
  | Ok model =>
    obtain ⟨checked, polygon_call, actual⟩ := bind_returned _ _ _ actual
    rcases checked with ⟨checked, reached⟩
    have polygon_debit := polygon_work_bound model slabs view.inherited polygon reached checked polygon_call
    cases checked with
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      rcases actual with ⟨_, rfl, rfl⟩
      exact ⟨polygon_debit.1, polygon_debit.2, Nat.le_refl _, by omega⟩
    | Ok bound =>
      obtain ⟨duration, _, actual⟩ := bind_returned _ _ _ actual
      obtain ⟨history, _, actual⟩ := bind_returned _ _ _ actual
      cases history with
      | Err error =>
        simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
        rcases actual with ⟨_, rfl, rfl⟩
        exact ⟨polygon_debit.1, polygon_debit.2, Nat.le_refl _, by omega⟩
      | Ok expected =>
        obtain ⟨elapsed, _, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨agrees, _, actual⟩ := bind_returned _ _ _ actual
        cases agrees with
        | false =>
          obtain ⟨bits, _, actual⟩ := bind_returned _ _ _ actual
          simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
          rcases actual with ⟨_, rfl, rfl⟩
          exact ⟨polygon_debit.1, polygon_debit.2, Nat.le_refl _, by omega⟩
        | true =>
          obtain ⟨captured, capture_call, actual⟩ := bind_returned _ _ _ actual
          rcases captured with ⟨captured, retained⟩
          have capture_debit := capture_work_bound bound capture retained captured capture_call
          cases captured with
          | Err error =>
            simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
            rcases actual with ⟨_, rfl, rfl⟩
            exact ⟨polygon_debit.1, polygon_debit.2, capture_debit⟩
          | Ok owned =>
            simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
            rcases actual with ⟨_, rfl, rfl⟩
            exact ⟨polygon_debit.1, polygon_debit.2, capture_debit⟩

/-- A normal replacement spends at most one credit of each supplied work budget. -/
theorem replacement_work_bound (pending : PendingGuardedDelay) (slabs : Slice PolygonSlab)
    (polygon updated : PolygonBudget) (capture final : PolygonCaptureBudget)
    (returned : AnalysisReturned) (back : AnalysisReturned → PendingGuardedDelay)
    (actual : PendingGuardedDelay.replace_analysis pending slabs polygon capture =
      ok (returned, back, updated, final)) :
    updated.remaining.val ≤ polygon.remaining.val ∧ polygon.remaining.val - updated.remaining.val ≤ 1 ∧
      final.remaining.val ≤ capture.remaining.val ∧ capture.remaining.val - final.remaining.val ≤ 1 := by
  obtain ⟨checked, called, shape, backwards⟩ :=
    replace_analysis_returned pending slabs polygon updated capture final returned back actual
  exact checker_work_bound _ slabs polygon updated capture final checked called

private theorem manifest_work_bound (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget updated : CellGuardBudget)
    (returned : core.result.Result Unit ManifestCheckError) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : Manifest.check_owned_from manifest entry owned budget = ok (returned, updated)) :
    updated.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - updated.remaining.val ≤ manifest.count.val := by
  have meaning := OwnedManifest.returned_meaning manifest bound owned entry budget updated returned
    bounded admitted same actual
  cases returned with
  | Ok done =>
    have debit := meaning.1
    omega
  | Err error =>
    cases error with
    | Guard stopped reason =>
      have inside := meaning.original
      obtain ⟨before, prefix_debit, failed, outcome⟩ := meaning.failed
      rcases outcome with unpaid | paid
      · have debit := unpaid.2.2.2
        omega
      · have debit := paid.2.2
        omega
    | Unresolved stopped slab =>
      have inside := meaning.original
      have debit := meaning.debit
      omega

/-- The retained invariant supplies the analysis provenance for every reached manifest suffix. -/
theorem resume_work_bound (staged : StagedEpisodeDelay) (manifest : Manifest) (request : DelayRequest)
    (pending : PendingGuardedDelay) (budget updated : CellGuardBudget) (returned : GuardedDelayProgress)
    (back : GuardedDelayProgress → PendingGuardedDelay)
    (valid : GuardedContinuationInvariant.Invariant staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (returned, back, updated)) :
    updated.remaining.val ≤ budget.remaining.val ∧ budget.remaining.val - updated.remaining.val ≤ manifest.count.val := by
  cases phase : pending.phase with
  | NeedsAnalysis =>
    have unchanged := (resume_no_guard_work pending budget updated returned back
      (by simp only [phase, NoGuardWork]) actual).2.1
    rw [unchanged]
    omega
  | Checked analysis checkpoint =>
    cases checkpoint with
    | Unpaid entry =>
      have checked : Nonempty (SavedAnalysis staged manifest analysis) ∧
          CheckpointValid manifest analysis (.Unpaid entry) := by simpa only [phase] using valid.phase
      obtain ⟨saved⟩ := checked.1
      cases returned with
      | Pending resumed =>
        obtain ⟨error, called, retained⟩ := resume_unpaid_pending_custody
          pending resumed analysis entry budget updated back phase actual
        have called' : Manifest.check_owned_from manifest entry analysis budget = ok (.Err error, updated) := by
          simpa only [valid.manifest_retained] using called
        exact manifest_work_bound manifest saved.execution.bound analysis entry budget updated (.Err error)
          valid.bounded saved.execution.bound_admitted saved.execution.correspondence called'
      | Ready prepared =>
        obtain ⟨retained, restored, owned, start, observed_phase, called, captured⟩ :=
          resume_ready_custody pending budget updated prepared back actual
        have aligned : analysis = owned ∧ entry = start := by
          simpa only [phase, PendingPhase.Checked.injEq, ManifestCheckpoint.Unpaid.injEq] using observed_phase
        rcases aligned with ⟨rfl, rfl⟩
        have called' : Manifest.check_owned_from manifest entry analysis budget = ok (.Ok (), updated) := by
          simpa only [valid.manifest_retained] using called
        exact manifest_work_bound manifest saved.execution.bound analysis entry budget updated (.Ok ())
          valid.bounded saved.execution.bound_admitted saved.execution.correspondence called'
    | Unresolved entry slab =>
      have unchanged := (resume_no_guard_work pending budget updated returned back
        (by simp only [phase, NoGuardWork]) actual).2.1
      rw [unchanged]
      omega
    | GuardRefused entry error =>
      have unchanged := (resume_no_guard_work pending budget updated returned back
        (by simp only [phase, NoGuardWork]) actual).2.1
      rw [unchanged]
      omega

end Navier.Verification.GuardedRunWorkAccounting

/-- info: 'Navier.Verification.GuardedRunWorkAccounting.replacement_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunWorkAccounting.replacement_work_bound

/-- info: 'Navier.Verification.GuardedRunWorkAccounting.resume_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunWorkAccounting.resume_work_bound
