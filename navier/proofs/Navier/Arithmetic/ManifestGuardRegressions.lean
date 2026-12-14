import Navier.Arithmetic.ManifestGuard

/-! Actual manifest call-chain, budget-priority and original-input regressions. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.ManifestGuard
open Navier.SourceProofs.Arithmetic.AffineGuard
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.ManifestGuardRegressions

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem same_budget (left right : CellGuardBudget)
    (same : left.remaining.val = right.remaining.val) : left = right := by
  cases left
  cases right
  congr 1
  scalar_tac

/-- Extend an actual terminal/refusal trace with actual earlier successful decisions. -/
private theorem prepend_successes (manifest : Manifest) (bound : PolygonBound)
    (entry stop : Std.Usize) (budget middle final : CellGuardBudget)
    (returned : core.result.Result Unit ManifestCheckError) (frames : Nat)
    (bounded : manifest.count.val ≤ 64) (ordered : entry.val ≤ stop.val)
    (stop_inside : stop.val ≤ manifest.count.val)
    (funded : middle.remaining.val + (stop.val - entry.val) = budget.remaining.val)
    (decided : ∀ index, entry.val ≤ index → index < stop.val →
      PolygonBound.cell_guard_decision bound (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold = ok (.Ok none))
    (rest : Trace manifest bound stop middle returned final frames) :
    ∃ total_frames, Trace manifest bound entry budget returned final total_frames ∧
      total_frames = frames + (stop.val - entry.val) := by
  generalize distance_eq : stop.val - entry.val = distance
  induction distance using Nat.strong_induction_on generalizing entry budget with
  | h distance ih =>
    by_cases finished : entry.val = stop.val
    · have same_entry : entry = stop := by scalar_tac
      have same : budget = middle := same_budget budget middle (by omega)
      subst entry
      subst budget
      exact ⟨frames, rest, by omega⟩
    have inside : entry.val < manifest.count.val := by omega
    have positive : 0 < budget.remaining.val := by omega
    obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive budget positive
    let updated : CellGuardBudget := ⟨remaining⟩
    let report := PolygonCellGuard.reportOf bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold none
    have called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated) :=
      PolygonCellGuard.check_success_equation _ _ _ _ _ _ charged (decided entry.val (Nat.le_refl _) (by omega))
    have large : 64 ≤ Std.Usize.max := by scalar_tac
    obtain ⟨next, increment, arithmetic⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := entry) (y := 1#usize)
        (by change entry.val + 1 ≤ Std.Usize.max; omega))
    have advanced : next.val = entry.val + 1 := by scalar_tac
    have after_paid : middle.remaining.val + (stop.val - next.val) = updated.remaining.val := by
      change middle.remaining.val + (stop.val - next.val) = remaining.val
      omega
    obtain ⟨total_frames, suffix, exact_frames⟩ := ih (stop.val - next.val) (by omega) next updated
      (by omega) after_paid (fun index lower upper => decided index (by omega) upper) rfl
    exact ⟨total_frames + 1,
      Trace.next entry next budget updated report returned final total_frames inside (by omega)
        called rfl increment advanced suffix, by omega⟩

private theorem complete (manifest : Manifest) (bound : PolygonBound) (budget : CellGuardBudget)
    (bounded : manifest.count.val ≤ 64) (exact_budget : budget.remaining.val = manifest.count.val)
    (decided : ∀ index, index < manifest.count.val →
      PolygonBound.cell_guard_decision bound (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold = ok (.Ok none)) :
    Manifest.check_bound manifest bound budget = ok (.Ok (), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize budget (.Ok ()) ⟨0#usize⟩ (manifest.count.val + 1) := by
  have terminal := Trace.terminal (manifest := manifest) (bound := bound) manifest.count ⟨0#usize⟩ (by scalar_tac)
  obtain ⟨frames, trace, exact_frames⟩ := prepend_successes manifest bound 0#usize manifest.count budget
    ⟨0#usize⟩ ⟨0#usize⟩ (.Ok ()) 1 bounded (by scalar_tac) (Nat.le_refl _) (by scalar_tac)
    (fun index lower upper => decided index upper) terminal
  have frames_eq : frames = manifest.count.val + 1 := by
    change frames = 1 + (manifest.count.val - 0) at exact_frames
    omega
  rw [frames_eq] at trace
  exact ⟨by simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace, trace⟩

theorem zero_entries_terminal (manifest : Manifest) (bound : PolygonBound)
    (budget : CellGuardBudget) (empty : manifest.count = 0#usize) :
    Manifest.check_bound manifest bound budget = ok (.Ok (), budget) := by
  simpa only [Manifest.check_bound] using check_from_terminal manifest 0#usize bound budget (by scalar_tac)

theorem one_original_entry (manifest : Manifest) (bound : PolygonBound)
    (count : manifest.count = 1#usize)
    (decided : PolygonBound.cell_guard_decision bound (boundaryAt manifest 0).cell
      (boundaryAt manifest 0).threshold = ok (.Ok none)) :
    Manifest.check_bound manifest bound ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize ⟨1#usize⟩ (.Ok ()) ⟨0#usize⟩ 2 := by
  have exact_count : manifest.count.val = 1 := by scalar_tac
  simpa only [exact_count] using complete manifest bound ⟨1#usize⟩ (by omega) (by scalar_tac)
    (fun index inside => by
      have zero : index = 0 := by omega
      simpa only [zero] using decided)

/-- Nine original manifest entries are legal although the separate slab cap is eight. -/
theorem nine_original_entries (manifest : Manifest) (bound : PolygonBound)
    (count : manifest.count = 9#usize)
    (decided : ∀ index, index < 9 → PolygonBound.cell_guard_decision bound
      (boundaryAt manifest index).cell (boundaryAt manifest index).threshold = ok (.Ok none)) :
    Manifest.check_bound manifest bound ⟨9#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize ⟨9#usize⟩ (.Ok ()) ⟨0#usize⟩ 10 := by
  have exact_count : manifest.count.val = 9 := by scalar_tac
  simpa only [exact_count] using complete manifest bound ⟨9#usize⟩ (by omega) (by scalar_tac)
    (fun index inside => decided index (by omega))

theorem sixty_four_original_entries (manifest : Manifest) (bound : PolygonBound)
    (count : manifest.count = 64#usize)
    (decided : ∀ index, index < 64 → PolygonBound.cell_guard_decision bound
      (boundaryAt manifest index).cell (boundaryAt manifest index).threshold = ok (.Ok none)) :
    Manifest.check_bound manifest bound ⟨64#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize ⟨64#usize⟩ (.Ok ()) ⟨0#usize⟩ 65 := by
  have exact_count : manifest.count.val = 64 := by scalar_tac
  simpa only [exact_count] using complete manifest bound ⟨64#usize⟩ (by omega) (by scalar_tac)
    (fun index inside => decided index (by omega))

theorem last_entry_sixty_three_paid_refusal (manifest : Manifest) (bound : PolygonBound)
    (error : CellGuardError) (count : manifest.count = 64#usize)
    (earlier : ∀ index, index < 63 → PolygonBound.cell_guard_decision bound
      (boundaryAt manifest index).cell (boundaryAt manifest index).threshold = ok (.Ok none))
    (refused : PolygonBound.cell_guard_decision bound (boundaryAt manifest 63).cell
      (boundaryAt manifest 63).threshold = ok (.Err error)) :
    Manifest.check_bound manifest bound ⟨64#usize⟩ = ok (.Err (.Guard 63#usize error), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize ⟨64#usize⟩ (.Err (.Guard 63#usize error)) ⟨0#usize⟩ 64 := by
  have last_call := PolygonCellGuard.check_refusal bound (boundaryAt manifest 63).cell
    (boundaryAt manifest 63).threshold ⟨1#usize⟩ ⟨0#usize⟩ error
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) refused
  have last_trace := Trace.guard (manifest := manifest) (bound := bound) 63#usize ⟨1#usize⟩ ⟨0#usize⟩ error
    (by scalar_tac) (by decide) last_call
  obtain ⟨frames, trace, exact_frames⟩ := prepend_successes manifest bound 0#usize 63#usize
    ⟨64#usize⟩ ⟨1#usize⟩ ⟨0#usize⟩ (.Err (.Guard 63#usize error)) 1 (by scalar_tac)
    (by decide) (by scalar_tac) (by decide) (fun index lower upper => earlier index upper) last_trace
  have frames_eq : frames = 64 := by exact exact_frames
  subst frames
  exact ⟨by simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace, trace⟩

theorem exhaustion_before_last_entry_decision (manifest : Manifest) (bound : PolygonBound)
    (count : manifest.count = 64#usize)
    (earlier : ∀ index, index < 63 → PolygonBound.cell_guard_decision bound
      (boundaryAt manifest index).cell (boundaryAt manifest index).threshold = ok (.Ok none)) :
    Manifest.check_bound manifest bound ⟨63#usize⟩ = ok (.Err (.Guard 63#usize .Exhausted), ⟨0#usize⟩) ∧
      Trace manifest bound 0#usize ⟨63#usize⟩ (.Err (.Guard 63#usize .Exhausted)) ⟨0#usize⟩ 64 := by
  have last_call := PolygonCellGuard.check_exhausted bound (boundaryAt manifest 63).cell
    (boundaryAt manifest 63).threshold ⟨0#usize⟩ rfl
  have last_trace := Trace.guard (manifest := manifest) (bound := bound) 63#usize ⟨0#usize⟩ ⟨0#usize⟩ .Exhausted
    (by scalar_tac) (by decide) last_call
  obtain ⟨frames, trace, exact_frames⟩ := prepend_successes manifest bound 0#usize 63#usize
    ⟨63#usize⟩ ⟨0#usize⟩ ⟨0#usize⟩ (.Err (.Guard 63#usize .Exhausted)) 1 (by scalar_tac)
    (by decide) (by scalar_tac) (by decide) (fun index lower upper => earlier index upper) last_trace
  have frames_eq : frames = 64 := by exact exact_frames
  subst frames
  exact ⟨by simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace, trace⟩

/-- The invalid original cell keeps its paid debit before any threshold decoding. -/
theorem paid_validation_error (manifest : Manifest) (bound : PolygonBound)
    (shape : Admitted manifest)
    (outside : (boundaryAt manifest 0).cell ≥ Slice.len bound.source) :
    Manifest.check_bound manifest bound ⟨1#usize⟩ =
      ok (.Err (.Guard 0#usize (.Cell (boundaryAt manifest 0).cell (Slice.len bound.source))), ⟨0#usize⟩) := by
  have decision := PolygonCellGuard.decision_bounds_refusal bound (boundaryAt manifest 0).cell
    (boundaryAt manifest 0).threshold outside
  have called := PolygonCellGuard.check_refusal bound (boundaryAt manifest 0).cell
    (boundaryAt manifest 0).threshold ⟨1#usize⟩ ⟨0#usize⟩ _
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) decision
  have trace := Trace.guard (manifest := manifest) (bound := bound) 0#usize ⟨1#usize⟩ ⟨0#usize⟩ _
    (by have nonempty := shape.nonempty; scalar_tac) (by decide) called
  simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace

theorem equality_is_unresolved (manifest : Manifest) (bound : PolygonBound)
    (decoded : binary64.Finite) (comparison : Bool) (shape : Admitted manifest)
    (admitted : PolygonCellGuard.Admitted bound)
    (inside : (boundaryAt manifest 0).cell.val < bound.source.val.length)
    (threshold_call : finite (boundaryAt manifest 0).threshold.bits .Threshold
      (boundaryAt manifest 0).cell = ok (.Ok decoded))
    (evidence : PolygonCellGuard.SlabEvidence
      (PolygonCellGuard.cellAt bound.source (boundaryAt manifest 0).cell.val)
      (PolygonCellGuard.slabAt bound 0).endpoint bound.radii 0#usize (boundaryAt manifest 0).cell decoded comparison)
    (contact : PolygonCellGuard.Upper
      (PolygonCellGuard.cellAt bound.source (boundaryAt manifest 0).cell.val)
      (PolygonCellGuard.cellAt (PolygonCellGuard.slabAt bound 0).endpoint (boundaryAt manifest 0).cell.val)
      (PolygonCellGuard.radiusAt bound.radii 0) = finiteValue decoded) :
    Manifest.check_bound manifest bound ⟨1#usize⟩ = ok (.Err (.Unresolved 0#usize 0#usize), ⟨0#usize⟩) := by
  have suffix := PolygonCellGuard.suffix_equality_unresolved bound 0#usize (boundaryAt manifest 0).cell
    (PolygonCellGuard.cellAt bound.source (boundaryAt manifest 0).cell.val) decoded comparison
    (by have nonempty := admitted.nonempty; scalar_tac) evidence contact
  have decision := (PolygonCellGuard.decision_suffix bound (boundaryAt manifest 0).cell
    (boundaryAt manifest 0).threshold decoded (by scalar_tac) threshold_call
    (PolygonCellGuard.read_cell _ _ inside)).trans suffix
  have called := PolygonCellGuard.check_success_equation bound (boundaryAt manifest 0).cell
    (boundaryAt manifest 0).threshold ⟨1#usize⟩ ⟨0#usize⟩ (some 0#usize)
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) decision
  have trace := Trace.unresolved (manifest := manifest) (bound := bound) 0#usize ⟨1#usize⟩ ⟨0#usize⟩
    (PolygonCellGuard.reportOf bound (boundaryAt manifest 0).cell (boundaryAt manifest 0).threshold (some 0#usize))
    0#usize (by have nonempty := shape.nonempty; scalar_tac) (by decide) called rfl rfl
  simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace

/-- Entry zero's slab one stops traversal before entry one's earlier slab zero. -/
theorem entry_major_priority_across_different_slabs (manifest : Manifest) (bound : PolygonBound)
    (count : manifest.count = 2#usize)
    (first : PolygonBound.cell_guard_decision bound (boundaryAt manifest 0).cell
      (boundaryAt manifest 0).threshold = ok (.Ok (some 1#usize)))
    (later : PolygonBound.cell_guard_decision bound (boundaryAt manifest 1).cell
      (boundaryAt manifest 1).threshold = ok (.Ok (some 0#usize))) :
    Manifest.check_bound manifest bound ⟨2#usize⟩ = ok (.Err (.Unresolved 0#usize 1#usize), ⟨1#usize⟩) ∧
      PolygonBound.cell_guard_decision bound (boundaryAt manifest 1).cell
        (boundaryAt manifest 1).threshold = ok (.Ok (some 0#usize)) := by
  have called := PolygonCellGuard.check_success_equation bound (boundaryAt manifest 0).cell
    (boundaryAt manifest 0).threshold ⟨2#usize⟩ ⟨1#usize⟩ (some 1#usize)
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) first
  have trace := Trace.unresolved (manifest := manifest) (bound := bound) 0#usize ⟨2#usize⟩ ⟨1#usize⟩
    (PolygonCellGuard.reportOf bound (boundaryAt manifest 0).cell (boundaryAt manifest 0).threshold (some 1#usize))
    1#usize (by scalar_tac) (by decide) called rfl rfl
  exact ⟨by simpa only [Manifest.check_bound] using trace_called _ _ _ _ _ _ _ trace, later⟩

theorem unchanged_original_borrowed_data (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (shape : Admitted manifest)
    (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Ok (), updated)) :
    ∀ index, index < manifest.count.val →
      ∃ (entry : Std.Usize) (before after : CellGuardBudget) (report : PolygonCellGuard),
        entry.val = index ∧ Array.index_usize manifest.entries entry = ok (boundaryAt manifest index) ∧
        PolygonBound.check_cell_guard bound (boundaryAt manifest index).cell
          (boundaryAt manifest index).threshold before = ok (.Ok report, after) ∧
        PolygonCellGuard.impl.bound report = ok bound ∧
        PolygonCellGuard.impl.cell report = ok (boundaryAt manifest index).cell ∧
        PolygonCellGuard.impl.threshold report = ok (boundaryAt manifest index).threshold := by
  intro index inside
  obtain ⟨entry, before, after, report, original, boundary_read, checked, readout⟩ :=
    successful_original_reads _ _ _ _ shape.bounded admitted called index inside
  exact ⟨entry, before, after, report, original, boundary_read, checked,
    readout.bound_read, readout.cell_read, readout.threshold_read⟩

end Navier.SourceProofs.Arithmetic.ManifestGuardRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.zero_entries_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.zero_entries_terminal

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.one_original_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.one_original_entry

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.nine_original_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.nine_original_entries

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.sixty_four_original_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.sixty_four_original_entries

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.last_entry_sixty_three_paid_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.last_entry_sixty_three_paid_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.exhaustion_before_last_entry_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.exhaustion_before_last_entry_decision

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.paid_validation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.paid_validation_error

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.equality_is_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.equality_is_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.entry_major_priority_across_different_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.entry_major_priority_across_different_slabs

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.unchanged_original_borrowed_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuardRegressions.unchanged_original_borrowed_data
