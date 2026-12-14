import Navier.Verification.OwnedManifest

/-! Regressions for paid suffixes, original duplicates and cursor provenance. -/

namespace Navier.Verification.OwnedManifestRegressions

open Aeneas Aeneas.Std Result NavierEpisodeProducerSource
open hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic Navier.Verification.OwnedManifest

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

theorem empty_manifest_does_not_charge (manifest : Manifest) (owned : OwnedPolygonBound)
    (budget : CellGuardBudget) :
    Manifest.check_owned_from { manifest with count := 0#usize } 0#usize owned budget =
      ok (.Ok (), budget) := by
  apply check_terminal
  scalar_tac

/-- The Rust helper's terminal branch alone cannot authorize a saved cursor. -/
theorem past_end_success_is_not_cursor_provenance (manifest : Manifest) (owned : OwnedPolygonBound)
    (budget : CellGuardBudget) :
    Manifest.check_owned_from { manifest with count := 0#usize } 1#usize owned budget =
      ok (.Ok (), budget) ∧ ¬(1#usize).val ≤ (0#usize).val := by
  refine ⟨check_terminal _ _ _ _ (by scalar_tac), ?_⟩
  scalar_tac

theorem zero_credit_keeps_current_entry_unpaid (manifest : Manifest) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (bounded : manifest.count.val ≤ 64) (inside : entry.val < manifest.count.val) :
    Manifest.check_owned_from manifest entry owned ⟨0#usize⟩ =
      ok (.Err (.Guard entry .Exhausted), ⟨0#usize⟩) :=
  check_exhausted_entry manifest entry owned ⟨0#usize⟩ bounded inside rfl

theorem exhausted_suffix_debits_only_earlier_entries (manifest : Manifest) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (start entry : Std.Usize) (budget updated : CellGuardBudget)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned)
    (actual : Manifest.check_owned_from manifest start owned budget =
      ok (.Err (.Guard entry .Exhausted), updated)) :
    updated.remaining = 0#usize ∧ budget.remaining.val = entry.val - start.val ∧
      Covered manifest owned start.val entry.val := by
  obtain ⟨lower, inside, empty, spent, earlier, unpaid⟩ :=
    exhausted_stop manifest bound owned start entry budget updated bounded admitted same actual
  exact ⟨empty, spent, passed_covered _ _ _ _ _ _ admitted same earlier⟩

theorem current_nonexhausted_refusal_is_paid_and_terminal (manifest : Manifest) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (entry : Std.Usize) (budget updated : CellGuardBudget) (error : CellGuardError)
    (bounded : manifest.count.val ≤ 64) (inside : entry.val < manifest.count.val)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (not_exhausted : error ≠ .Exhausted)
    (checked : OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Err error, updated)) :
    Manifest.check_owned_from manifest entry owned budget = ok (.Err (.Guard entry error), updated) ∧
      updated.remaining.val + 1 = budget.remaining.val ∧
      Trace manifest owned entry budget (.Err (.Guard entry error)) updated 1 := by
  have trace := Trace.guard (manifest := manifest) (bound := owned) entry budget updated error
    inside (by omega) checked
  have actual := trace_called _ _ _ _ _ _ _ trace
  have stopped := paid_guard_stop manifest bound owned entry entry budget updated error
    bounded admitted same not_exhausted actual
  exact ⟨actual, by have spent := stopped.2.2.1; omega, trace⟩

theorem current_unresolved_is_paid_and_terminal (manifest : Manifest) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (entry slab : Std.Usize) (budget updated : CellGuardBudget)
    (bounded : manifest.count.val ≤ 64) (inside : entry.val < manifest.count.val)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (checked : OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok (some slab), updated)) :
    Manifest.check_owned_from manifest entry owned budget = ok (.Err (.Unresolved entry slab), updated) ∧
      updated.remaining.val + 1 = budget.remaining.val ∧
      Trace manifest owned entry budget (.Err (.Unresolved entry slab)) updated 1 := by
  have trace := Trace.unresolved (manifest := manifest) (bound := owned) entry budget updated slab
    inside (by omega) checked
  have actual := trace_called _ _ _ _ _ _ _ trace
  have stopped := unresolved_stop manifest bound owned entry entry slab budget updated
    bounded admitted same actual
  exact ⟨actual, by have spent := stopped.debit; omega, trace⟩

/-- Duplicate words still occupy two indices and require two distinct paid budgets. -/
theorem duplicate_entries_are_paid_separately (manifest : Manifest) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (budget updated : CellGuardBudget) (two : manifest.count.val = 2)
    (duplicates : boundaryAt manifest 0 = boundaryAt manifest 1)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (actual : Manifest.check_owned_from manifest 0#usize owned budget = ok (.Ok (), updated)) :
    updated.remaining.val + 2 = budget.remaining.val ∧
      ∃ first second after_first after_second : CellGuardBudget,
        first.remaining.val = budget.remaining.val ∧ second.remaining.val + 1 = budget.remaining.val ∧
        first ≠ second ∧
        OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest 0).cell
          (boundaryAt manifest 0).threshold first = ok (.Ok none, after_first) ∧
        OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest 0).cell
          (boundaryAt manifest 0).threshold second = ok (.Ok none, after_second) := by
  have passed := successful_suffix manifest bound owned 0#usize budget updated (by omega) admitted same actual
  obtain ⟨entry0, first, after_first, original0, debit0, called0⟩ :=
    passed.2.1 0 (by scalar_tac) (by omega)
  obtain ⟨entry1, second, after_second, original1, debit1, called1⟩ :=
    passed.2.1 1 (by scalar_tac) (by omega)
  have distinct : first ≠ second := by
    intro equal
    rw [equal] at debit0
    have zero : (0#usize).val = 0 := by scalar_tac
    omega
  refine ⟨?_, first, second, after_first, after_second, ?_, ?_, distinct, called0, ?_⟩
  · have spent := passed.1
    have zero : (0#usize).val = 0 := by scalar_tac
    omega
  · have zero : (0#usize).val = 0 := by scalar_tac
    omega
  · have zero : (0#usize).val = 0 := by scalar_tac
    omega
  · simpa only [← duplicates] using called1

theorem successful_suffix_checks_only_remaining_count (manifest : Manifest) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (start : Std.Usize) (budget updated : CellGuardBudget)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned)
    (actual : Manifest.check_owned_from manifest start owned budget = ok (.Ok (), updated)) :
    updated.remaining.val + (manifest.count.val - start.val) = budget.remaining.val ∧
      Covered manifest owned start.val manifest.count.val := by
  have passed := successful_suffix manifest bound owned start budget updated bounded admitted same actual
  exact ⟨passed.1, passed.2.2⟩

theorem prior_prefix_and_successful_suffix_cover_every_original_entry
    (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start : Std.Usize) (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (cursor_valid : start.val ≤ manifest.count.val) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) (prior : Covered manifest owned 0 start.val)
    (actual : Manifest.check_owned_from manifest start owned budget = ok (.Ok (), updated)) :
    Covered manifest owned 0 manifest.count.val ∧
      ∀ index, index < manifest.count.val → ∀ slab, slab < bound.slabs.val.length →
        PolygonCellGuard.cellUpper bound (boundaryAt manifest index).cell slab <
          PolygonCellGuard.wordValue (boundaryAt manifest index).threshold.bits := by
  have complete := (returned_prefix manifest bound owned start budget updated (.Ok ()) bounded
    cursor_valid admitted same prior actual).2.2
  exact ⟨complete, fun index inside => covered_strictly_below manifest bound owned 0 manifest.count.val
    admitted same complete index (Nat.zero_le _) inside⟩

end Navier.Verification.OwnedManifestRegressions

/-- info: 'Navier.Verification.OwnedManifestRegressions.empty_manifest_does_not_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.empty_manifest_does_not_charge

/-- info: 'Navier.Verification.OwnedManifestRegressions.past_end_success_is_not_cursor_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.past_end_success_is_not_cursor_provenance

/-- info: 'Navier.Verification.OwnedManifestRegressions.zero_credit_keeps_current_entry_unpaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.zero_credit_keeps_current_entry_unpaid

/-- info: 'Navier.Verification.OwnedManifestRegressions.exhausted_suffix_debits_only_earlier_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.exhausted_suffix_debits_only_earlier_entries

/-- info: 'Navier.Verification.OwnedManifestRegressions.current_nonexhausted_refusal_is_paid_and_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.current_nonexhausted_refusal_is_paid_and_terminal

/-- info: 'Navier.Verification.OwnedManifestRegressions.current_unresolved_is_paid_and_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.current_unresolved_is_paid_and_terminal

/-- info: 'Navier.Verification.OwnedManifestRegressions.duplicate_entries_are_paid_separately' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.duplicate_entries_are_paid_separately

/-- info: 'Navier.Verification.OwnedManifestRegressions.successful_suffix_checks_only_remaining_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.successful_suffix_checks_only_remaining_count

/-- info: 'Navier.Verification.OwnedManifestRegressions.prior_prefix_and_successful_suffix_cover_every_original_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifestRegressions.prior_prefix_and_successful_suffix_cover_every_original_entry
