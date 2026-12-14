import Navier.EpisodeProducerSource.Funs
import Navier.Arithmetic.ManifestGuard
import Navier.Verification.OwnedPolygonBridge

/-! Ordered call evidence for the actual owned-analysis manifest traversal.
Successful return alone does not validate an arbitrary starting cursor: prefix
provenance is separate and composes only for the same manifest and analysis.
-/

namespace Navier.Verification.OwnedManifest

open Aeneas Aeneas.Std Result WP NavierEpisodeProducerSource
open hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

abbrev boundaryAt := ManifestGuard.boundaryAt

private theorem read_boundary (manifest : Manifest) (entry : Std.Usize)
    (inside : entry.val < 64) :
    Array.index_usize manifest.entries entry = ok (boundaryAt manifest entry.val) := by
  obtain ⟨boundary, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec manifest.entries entry (by scalar_tac))
  have in_array : entry.val < manifest.entries.val.length := by
    rw [manifest.entries.property]
    exact inside
  simpa only [boundaryAt, ManifestGuard.boundaryAt, List.getElem?_eq_getElem in_array,
    Option.getD_some, same] using called

theorem check_terminal (manifest : Manifest) (entry : Std.Usize)
    (bound : OwnedPolygonBound) (budget : CellGuardBudget) (finished : entry ≥ manifest.count) :
    Manifest.check_owned_from manifest entry bound budget = ok (.Ok (), budget) := by
  rw [Manifest.check_owned_from.eq_def]
  simp only [if_pos finished]

theorem read_original (manifest : Manifest) (entry : Std.Usize) (inside : entry.val < 64) :
    Array.index_usize manifest.entries entry = ok (boundaryAt manifest entry.val) :=
  read_boundary manifest entry inside

private theorem check_guard (manifest : Manifest) (entry : Std.Usize)
    (bound : OwnedPolygonBound) (budget updated : CellGuardBudget) (error : CellGuardError)
    (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Err error, updated)) :
    Manifest.check_owned_from manifest entry bound budget = ok (.Err (.Guard entry error), updated) := by
  rw [Manifest.check_owned_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, bind_tc_ok]

private theorem check_unresolved (manifest : Manifest) (entry : Std.Usize)
    (bound : OwnedPolygonBound) (budget updated : CellGuardBudget) (slab : Std.Usize)
    (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok (some slab), updated)) :
    Manifest.check_owned_from manifest entry bound budget = ok (.Err (.Unresolved entry slab), updated) := by
  rw [Manifest.check_owned_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, bind_tc_ok]

private theorem check_next (manifest : Manifest) (entry next : Std.Usize)
    (bound : OwnedPolygonBound) (budget updated : CellGuardBudget)
    (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok none, updated))
    (increment : entry + 1#usize = ok next) :
    Manifest.check_owned_from manifest entry bound budget =
      Manifest.check_owned_from manifest next bound updated := by
  rw [Manifest.check_owned_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, increment, bind_tc_ok]

/-- Every step records the original indexed entry and the same immutable analysis. -/
inductive Trace (manifest : Manifest) (bound : OwnedPolygonBound) : Std.Usize → CellGuardBudget →
    core.result.Result Unit ManifestCheckError → CellGuardBudget → Nat → Prop
  | terminal (entry : Std.Usize) (budget : CellGuardBudget) (finished : entry ≥ manifest.count) :
      Trace manifest bound entry budget (.Ok ()) budget 1
  | guard (entry : Std.Usize) (budget updated : CellGuardBudget) (error : CellGuardError)
      (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Err error, updated)) :
      Trace manifest bound entry budget (.Err (.Guard entry error)) updated 1
  | unresolved (entry : Std.Usize) (budget updated : CellGuardBudget) (slab : Std.Usize)
      (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Ok (some slab), updated)) :
      Trace manifest bound entry budget (.Err (.Unresolved entry slab)) updated 1
  | next (entry next : Std.Usize) (budget updated : CellGuardBudget)
      (returned : core.result.Result Unit ManifestCheckError) (final : CellGuardBudget) (frames : Nat)
      (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Ok none, updated))
      (increment : entry + 1#usize = ok next) (advanced : next.val = entry.val + 1)
      (rest : Trace manifest bound next updated returned final frames) :
      Trace manifest bound entry budget returned final (frames + 1)

theorem trace_called (manifest : Manifest) (bound : OwnedPolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat)
    (trace : Trace manifest bound entry budget returned updated frames) :
    Manifest.check_owned_from manifest entry bound budget = ok (returned, updated) := by
  induction trace with
  | terminal entry budget finished => exact check_terminal manifest entry bound budget finished
  | guard entry budget updated error inside slot called =>
    exact check_guard manifest entry bound budget updated error inside slot called
  | unresolved entry budget updated slab inside slot called =>
    exact check_unresolved manifest entry bound budget updated slab inside slot called
  | next entry next budget updated returned final frames inside slot called increment advanced rest ih =>
    exact (check_next manifest entry next bound budget updated inside slot called increment).trans ih

/-- Every normal return has an actual ordered trace; checker totality is unnecessary. -/
theorem check_returned (manifest : Manifest) (entry : Std.Usize) (bound : OwnedPolygonBound)
    (budget updated : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (bounded : manifest.count.val ≤ 64)
    (called : Manifest.check_owned_from manifest entry bound budget = ok (returned, updated)) :
    ∃ frames, Trace manifest bound entry budget returned updated frames := by
  generalize remaining_eq : manifest.count.val - entry.val = remaining
  induction remaining using Nat.strong_induction_on generalizing entry budget updated returned with
  | h remaining ih =>
    by_cases finished : entry ≥ manifest.count
    · have identities : returned = .Ok () ∧ updated = budget := by
        simpa only [Result.ok.injEq, Prod.mk.injEq] using
          called.symm.trans (check_terminal manifest entry bound budget finished)
      obtain ⟨same_return, same_budget⟩ := identities
      subst returned
      subst updated
      exact ⟨1, Trace.terminal entry budget finished⟩
    have inside : entry.val < manifest.count.val := by scalar_tac
    have slot : entry.val < 64 := by omega
    rw [Manifest.check_owned_from.eq_def] at called
    simp only [if_neg finished, read_boundary manifest entry slot, bind_tc_ok] at called
    cases checked : OwnedPolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget with
    | fail error => simp only [checked, bind_tc_fail] at called; cases called
    | div => simp only [checked, bind_tc_div] at called; cases called
    | ok pair =>
      rcases pair with ⟨result, after⟩
      simp! only [checked, bind_tc_ok] at called
      cases result with
      | Err error =>
        have identities : returned = .Err (.Guard entry error) ∧ updated = after := by
          simpa! only [Result.ok.injEq, Prod.mk.injEq] using called.symm
        obtain ⟨same_return, same_budget⟩ := identities
        subst returned
        subst updated
        exact ⟨1, Trace.guard entry budget after error inside slot checked⟩
      | Ok unresolved =>
        cases unresolved with
        | some slab =>
          have identities : returned = .Err (.Unresolved entry slab) ∧ updated = after := by
            simpa! only [Result.ok.injEq, Prod.mk.injEq] using called.symm
          obtain ⟨same_return, same_budget⟩ := identities
          subst returned
          subst updated
          exact ⟨1, Trace.unresolved entry budget after slab inside slot checked⟩
        | none =>
          have large : 64 ≤ Std.Usize.max := by scalar_tac
          obtain ⟨next, increment, arithmetic⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := entry) (y := 1#usize)
              (by change entry.val + 1 ≤ Std.Usize.max; omega))
          have advanced : next.val = entry.val + 1 := by scalar_tac
          simp only [increment, bind_tc_ok] at called
          obtain ⟨frames, rest⟩ := ih (manifest.count.val - next.val) (by omega)
            next after updated returned called rfl
          exact ⟨frames + 1, Trace.next entry next budget after returned updated frames
            inside slot checked increment advanced rest⟩

theorem trace_frames_bound (manifest : Manifest) (bound : OwnedPolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat)
    (trace : Trace manifest bound entry budget returned updated frames) :
    frames ≤ manifest.count.val - entry.val + 1 := by
  induction trace with
  | terminal => omega
  | guard => omega
  | unresolved => omega
  | next entry next budget updated returned final frames inside slot called increment advanced rest ih => omega

def FramesExact (manifest : Manifest) (start : Std.Usize)
    (returned : core.result.Result Unit ManifestCheckError) (frames : Nat) : Prop :=
  match returned with
  | .Ok _ => frames = manifest.count.val - start.val + 1
  | .Err (.Guard entry _) | .Err (.Unresolved entry _) =>
      start.val ≤ entry.val ∧ entry.val < manifest.count.val ∧ frames = entry.val - start.val + 1

theorem trace_frames_exact (manifest : Manifest) (bound : OwnedPolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat)
    (trace : Trace manifest bound entry budget returned updated frames) :
    FramesExact manifest entry returned frames := by
  induction trace with
  | terminal entry budget finished =>
    have finished_val : manifest.count.val ≤ entry.val := by scalar_tac
    change 1 = manifest.count.val - entry.val + 1
    omega
  | guard entry budget updated error inside slot called => exact ⟨Nat.le_refl _, inside, by omega⟩
  | unresolved entry budget updated slab inside slot called => exact ⟨Nat.le_refl _, inside, by omega⟩
  | next entry next budget updated returned final frames inside slot called increment advanced rest ih =>
    cases returned with
    | Ok value =>
      change frames = manifest.count.val - next.val + 1 at ih
      change frames + 1 = manifest.count.val - entry.val + 1
      omega
    | Err error =>
      cases error <;> exact ⟨by have lower := ih.1; omega, ih.2.1,
        by have lower := ih.1; have exact_frames := ih.2.2; omega⟩

def cursor (manifest : Manifest) (returned : core.result.Result Unit ManifestCheckError) : Nat :=
  match returned with
  | .Ok _ => manifest.count.val
  | .Err (.Guard entry _) | .Err (.Unresolved entry _) => entry.val

theorem returned_cursor (manifest : Manifest) (entry : Std.Usize) (bound : OwnedPolygonBound)
    (budget updated : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (bounded : manifest.count.val ≤ 64) (start : entry.val ≤ manifest.count.val)
    (called : Manifest.check_owned_from manifest entry bound budget = ok (returned, updated)) :
    entry.val ≤ cursor manifest returned ∧ cursor manifest returned ≤ manifest.count.val := by
  obtain ⟨frames, trace⟩ := check_returned manifest entry bound budget updated returned bounded called
  have exact_frames := trace_frames_exact manifest bound entry budget returned updated frames trace
  cases returned with
  | Ok value => exact ⟨start, Nat.le_refl _⟩
  | Err error => cases error <;> exact ⟨exact_frames.1, Nat.le_of_lt exact_frames.2.1⟩

private theorem cell_returned (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (returned : core.result.Result (Option Std.Usize) CellGuardError)
    (called : OwnedPolygonBound.check_cell_guard owned cell threshold budget = ok (returned, updated)) :
    OwnedPolygon.CheckOutcome bound cell threshold budget (returned, updated) := by
  apply OwnedPolygon.check_returned bound owned admitted same cell threshold budget updated returned
  rwa [← OwnedPolygonBridge.check_agrees]

private theorem cell_success (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (unresolved : Option Std.Usize)
    (called : OwnedPolygonBound.check_cell_guard owned cell threshold budget = ok (.Ok unresolved, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧
      PolygonCellGuard.Decision bound cell threshold (.Ok unresolved) := by
  have checked := cell_returned bound owned admitted same cell threshold budget updated (.Ok unresolved) called
  by_cases empty : budget.remaining = 0#usize
  · simp only [OwnedPolygon.CheckOutcome, if_pos empty, Prod.mk.injEq, reduceCtorEq,
      false_and] at checked
  · simpa only [OwnedPolygon.CheckOutcome, if_neg empty] using checked

private theorem decision_not_exhausted (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (error : CellGuardError)
    (checked : PolygonCellGuard.Decision bound cell threshold (.Err error)) : error ≠ .Exhausted := by
  cases checked with
  | bounds => intro impossible; cases impossible
  | threshold => intro impossible; cases impossible
  | suffix inside decoded accepted returned frames trace bounded =>
    have refusal := PolygonCellGuard.trace_meaning bound cell decoded 0#usize
      (PolygonCellGuard.cellAt bound.source cell.val) (.Err error) frames trace
    change error = .Nonfinite .Source cell at refusal
    rw [refusal]
    intro impossible
    cases impossible

/-- Every prefix witness contains paid calls at the original absolute indices. -/
def Passed (manifest : Manifest) (owned : OwnedPolygonBound) (start stop : Nat)
    (budget : CellGuardBudget) : Prop :=
  ∀ index, start ≤ index → index < stop →
    ∃ (entry : Std.Usize) (before after : CellGuardBudget),
      entry.val = index ∧ before.remaining.val + (index - start) = budget.remaining.val ∧
      OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold before = ok (.Ok none, after)

private theorem passed_empty (manifest : Manifest) (owned : OwnedPolygonBound)
    (start : Nat) (budget : CellGuardBudget) : Passed manifest owned start start budget := by
  intro index lower upper
  omega

private theorem passed_next (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (entry next : Std.Usize) (budget updated : CellGuardBudget) (stop : Nat)
    (advanced : next.val = entry.val + 1)
    (called : OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok none, updated))
    (rest : Passed manifest owned next.val stop updated) :
    Passed manifest owned entry.val stop budget := by
  have debit := (cell_success bound owned admitted same _ _ _ _ _ called).1
  intro index lower upper
  by_cases current : index = entry.val
  · subst index
    exact ⟨entry, budget, updated, rfl, by omega, called⟩
  · obtain ⟨checked, before, after, original, paid, checked_call⟩ := rest index (by omega) upper
    exact ⟨checked, before, after, original, by omega, checked_call⟩

structure GuardStop (manifest : Manifest) (owned : OwnedPolygonBound) (start : Std.Usize)
    (budget updated : CellGuardBudget) (entry : Std.Usize) (error : CellGuardError) : Prop where
  after_start : start.val ≤ entry.val
  original : entry.val < manifest.count.val
  earlier : Passed manifest owned start.val entry.val budget
  failed : ∃ before,
    before.remaining.val + (entry.val - start.val) = budget.remaining.val ∧
    OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold before = ok (.Err error, updated) ∧
    ((before.remaining = 0#usize ∧ error = .Exhausted ∧ updated = before ∧
        updated.remaining.val + (entry.val - start.val) = budget.remaining.val) ∨
      (0 < before.remaining.val ∧ error ≠ .Exhausted ∧
        updated.remaining.val + (entry.val - start.val) + 1 = budget.remaining.val))

structure UnresolvedStop (manifest : Manifest) (owned : OwnedPolygonBound) (start : Std.Usize)
    (budget updated : CellGuardBudget) (entry slab : Std.Usize) : Prop where
  after_start : start.val ≤ entry.val
  original : entry.val < manifest.count.val
  earlier : Passed manifest owned start.val entry.val budget
  failed : ∃ before,
    before.remaining.val + (entry.val - start.val) = budget.remaining.val ∧
    OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold before = ok (.Ok (some slab), updated)
  debit : updated.remaining.val + (entry.val - start.val) + 1 = budget.remaining.val

def Meaning (manifest : Manifest) (owned : OwnedPolygonBound) (start : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) : Prop :=
  match returned with
  | .Ok _ => updated.remaining.val + (manifest.count.val - start.val) = budget.remaining.val ∧
      Passed manifest owned start.val manifest.count.val budget
  | .Err (.Guard entry error) => GuardStop manifest owned start budget updated entry error
  | .Err (.Unresolved entry slab) => UnresolvedStop manifest owned start budget updated entry slab

theorem trace_meaning (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned)
    (trace : Trace manifest owned entry budget returned updated frames) :
    Meaning manifest owned entry budget returned updated := by
  induction trace with
  | terminal entry budget finished =>
    have finished_val : manifest.count.val ≤ entry.val := by scalar_tac
    refine ⟨by omega, ?_⟩
    intro index lower upper
    omega
  | guard entry budget updated error inside slot called =>
    have checked := cell_returned bound owned admitted same _ _ _ _ (.Err error) called
    refine ⟨Nat.le_refl _, inside, passed_empty _ _ _ _, budget, by omega, called, ?_⟩
    by_cases empty : budget.remaining = 0#usize
    · simp only [OwnedPolygon.CheckOutcome, if_pos empty, Prod.mk.injEq,
        core.result.Result.Err.injEq] at checked
      exact Or.inl ⟨empty, checked.1, checked.2, by rw [checked.2]; omega⟩
    · have positive : 0 < budget.remaining.val := by scalar_tac
      simp only [OwnedPolygon.CheckOutcome, if_neg empty] at checked
      exact Or.inr ⟨positive, decision_not_exhausted _ _ _ _ checked.2, by omega⟩
  | unresolved entry budget updated slab inside slot called =>
    have debit := (cell_success bound owned admitted same _ _ _ _ _ called).1
    exact ⟨Nat.le_refl _, inside, passed_empty _ _ _ _, ⟨budget, by omega, called⟩, by omega⟩
  | next entry next budget updated returned final frames inside slot called increment advanced rest ih =>
    have debit := (cell_success bound owned admitted same _ _ _ _ _ called).1
    cases returned with
    | Ok value =>
      exact ⟨by have paid := ih.1; omega,
        passed_next _ _ _ admitted same _ _ _ _ _ advanced called ih.2⟩
    | Err error =>
      cases error with
      | Guard failed error =>
        refine ⟨by have after_start := ih.after_start; omega, ih.original,
          passed_next _ _ _ admitted same _ _ _ _ _ advanced called ih.earlier, ?_⟩
        obtain ⟨before, prefix_debit, failed_call, outcome⟩ := ih.failed
        refine ⟨before, by have after_start := ih.after_start; omega, failed_call, ?_⟩
        rcases outcome with unpaid | paid
        · exact Or.inl ⟨unpaid.1, unpaid.2.1, unpaid.2.2.1,
            by have after_start := ih.after_start; have spent := unpaid.2.2.2; omega⟩
        · exact Or.inr ⟨paid.1, paid.2.1,
            by have after_start := ih.after_start; have spent := paid.2.2; omega⟩
      | Unresolved failed slab =>
        refine ⟨by have after_start := ih.after_start; omega, ih.original,
          passed_next _ _ _ admitted same _ _ _ _ _ advanced called ih.earlier, ?_,
          by have after_start := ih.after_start; have spent := ih.debit; omega⟩
        obtain ⟨before, prefix_debit, failed_call⟩ := ih.failed
        exact ⟨before, by have after_start := ih.after_start; omega, failed_call⟩

theorem returned_meaning (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget updated : CellGuardBudget)
    (returned : core.result.Result Unit ManifestCheckError) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest entry owned budget = ok (returned, updated)) :
    Meaning manifest owned entry budget returned updated := by
  obtain ⟨frames, trace⟩ := check_returned manifest entry owned budget updated returned bounded called
  exact trace_meaning manifest bound owned entry budget returned updated frames admitted same trace

/-- Totality uses the admitted analysis; trace inversion above does not. -/
theorem check_spec (manifest : Manifest) (entry : Std.Usize) (bound : PolygonBound)
    (owned : OwnedPolygonBound) (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned) :
    ∃ returned updated frames,
      Manifest.check_owned_from manifest entry owned budget = ok (returned, updated) ∧
      Trace manifest owned entry budget returned updated frames ∧ frames ≤ 65 := by
  generalize remaining_eq : manifest.count.val - entry.val = remaining
  induction remaining using Nat.strong_induction_on generalizing entry budget with
  | h remaining ih =>
    by_cases finished : entry ≥ manifest.count
    · have trace := Trace.terminal (manifest := manifest) (bound := owned) entry budget finished
      exact ⟨.Ok (), budget, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
    have inside : entry.val < manifest.count.val := by scalar_tac
    have slot : entry.val < 64 := by omega
    obtain ⟨checked, arithmetic_call, _⟩ := spec_imp_exists
      (OwnedPolygon.check_spec bound owned admitted same (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget)
    rcases checked with ⟨result, updated⟩
    have called : OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (result, updated) := by
      rwa [OwnedPolygonBridge.check_agrees]
    cases result with
    | Err error =>
      have trace := Trace.guard (manifest := manifest) (bound := owned) entry budget updated error inside slot called
      exact ⟨_, _, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
    | Ok unresolved =>
      cases unresolved with
      | some slab =>
        have trace := Trace.unresolved (manifest := manifest) (bound := owned) entry budget updated slab inside slot called
        exact ⟨_, _, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
      | none =>
        have large : 64 ≤ Std.Usize.max := by scalar_tac
        obtain ⟨next, increment, arithmetic⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := entry) (y := 1#usize)
            (by change entry.val + 1 ≤ Std.Usize.max; omega))
        have advanced : next.val = entry.val + 1 := by scalar_tac
        obtain ⟨returned, final, frames, rest_called, rest, _⟩ :=
          ih (manifest.count.val - next.val) (by omega) next updated rfl
        have trace := Trace.next (manifest := manifest) (bound := owned) entry next budget updated
          returned final frames inside slot called increment advanced rest
        exact ⟨returned, final, frames + 1, trace_called _ _ _ _ _ _ _ trace, trace,
          le_trans (trace_frames_bound _ _ _ _ _ _ _ trace) (by omega)⟩

/-- Historical paid receipts compose across calls, including budget replenishment. -/
def Covered (manifest : Manifest) (owned : OwnedPolygonBound) (start stop : Nat) : Prop :=
  ∀ index, start ≤ index → index < stop →
    ∃ (entry : Std.Usize) (before after : CellGuardBudget), entry.val = index ∧
      OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold before = ok (.Ok none, after) ∧
      0 < before.remaining.val ∧ after.remaining.val + 1 = before.remaining.val

theorem covered_empty (manifest : Manifest) (owned : OwnedPolygonBound) (start : Nat) :
    Covered manifest owned start start := by
  intro index lower upper
  omega

theorem covered_append (manifest : Manifest) (owned : OwnedPolygonBound) (start middle stop : Nat)
    (prior : Covered manifest owned start middle) (suffix : Covered manifest owned middle stop) :
    Covered manifest owned start stop := by
  intro index lower upper
  by_cases earlier : index < middle
  · exact prior index lower earlier
  · exact suffix index (by omega) upper

theorem passed_covered (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start stop : Nat) (budget : CellGuardBudget) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) (passed : Passed manifest owned start stop budget) :
    Covered manifest owned start stop := by
  intro index lower upper
  obtain ⟨entry, before, after, original, paid, called⟩ := passed index lower upper
  have debit := (cell_success bound owned admitted same _ _ _ _ _ called).1
  exact ⟨entry, before, after, original, called, by omega, debit⟩

theorem returned_covered (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget updated : CellGuardBudget)
    (returned : core.result.Result Unit ManifestCheckError) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest entry owned budget = ok (returned, updated)) :
    Covered manifest owned entry.val (cursor manifest returned) := by
  have meaning := returned_meaning manifest bound owned entry budget updated returned bounded admitted same called
  apply passed_covered manifest bound owned entry.val (cursor manifest returned) budget admitted same
  cases returned with
  | Ok value => exact meaning.2
  | Err error => cases error <;> exact meaning.earlier

/-- A resumed suffix extends only genuine receipts for this same analysis and manifest. -/
theorem returned_prefix (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget updated : CellGuardBudget)
    (returned : core.result.Result Unit ManifestCheckError) (bounded : manifest.count.val ≤ 64)
    (start : entry.val ≤ manifest.count.val) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) (prior : Covered manifest owned 0 entry.val)
    (called : Manifest.check_owned_from manifest entry owned budget = ok (returned, updated)) :
    entry.val ≤ cursor manifest returned ∧ cursor manifest returned ≤ manifest.count.val ∧
      Covered manifest owned 0 (cursor manifest returned) := by
  have bounds := returned_cursor manifest entry owned budget updated returned bounded start called
  exact ⟨bounds.1, bounds.2, covered_append manifest owned 0 entry.val _ prior
    (returned_covered manifest bound owned entry budget updated returned bounded admitted same called)⟩

theorem successful_suffix (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (entry : Std.Usize) (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest entry owned budget = ok (.Ok (), updated)) :
    updated.remaining.val + (manifest.count.val - entry.val) = budget.remaining.val ∧
      Passed manifest owned entry.val manifest.count.val budget ∧
      Covered manifest owned entry.val manifest.count.val := by
  have meaning := returned_meaning manifest bound owned entry budget updated (.Ok ()) bounded admitted same called
  exact ⟨meaning.1, meaning.2, passed_covered _ _ _ _ _ _ admitted same meaning.2⟩

theorem exhausted_stop (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start entry : Std.Usize) (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest start owned budget =
      ok (.Err (.Guard entry .Exhausted), updated)) :
    start.val ≤ entry.val ∧ entry.val < manifest.count.val ∧ updated.remaining = 0#usize ∧
      budget.remaining.val = entry.val - start.val ∧ Passed manifest owned start.val entry.val budget ∧
      ∃ before, before.remaining = 0#usize ∧ updated = before ∧
        OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
          (boundaryAt manifest entry.val).threshold before = ok (.Err .Exhausted, updated) := by
  have stopped := returned_meaning manifest bound owned start budget updated _ bounded admitted same called
  obtain ⟨before, prefix_debit, failed_call, outcome⟩ := stopped.failed
  rcases outcome with unpaid | paid
  · have empty : updated.remaining = 0#usize := by rw [unpaid.2.2.1, unpaid.1]
    have zero : updated.remaining.val = 0 := by scalar_tac
    exact ⟨stopped.after_start, stopped.original, empty, by
      have spent := unpaid.2.2.2
      omega, stopped.earlier, before, unpaid.1, unpaid.2.2.1, failed_call⟩
  · exact False.elim (paid.2.1 rfl)

theorem paid_guard_stop (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start entry : Std.Usize) (budget updated : CellGuardBudget) (error : CellGuardError)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) (not_exhausted : error ≠ .Exhausted)
    (called : Manifest.check_owned_from manifest start owned budget = ok (.Err (.Guard entry error), updated)) :
    start.val ≤ entry.val ∧ entry.val < manifest.count.val ∧
      updated.remaining.val + (entry.val - start.val) + 1 = budget.remaining.val ∧
      Passed manifest owned start.val entry.val budget ∧
      ∃ before, 0 < before.remaining.val ∧ before.remaining.val + (entry.val - start.val) = budget.remaining.val ∧
        OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest entry.val).cell
          (boundaryAt manifest entry.val).threshold before = ok (.Err error, updated) := by
  have stopped := returned_meaning manifest bound owned start budget updated _ bounded admitted same called
  obtain ⟨before, prefix_debit, failed_call, outcome⟩ := stopped.failed
  rcases outcome with unpaid | paid
  · exact False.elim (not_exhausted unpaid.2.1)
  · exact ⟨stopped.after_start, stopped.original, paid.2.2, stopped.earlier,
      before, paid.1, prefix_debit, failed_call⟩

theorem unresolved_stop (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start entry slab : Std.Usize) (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest start owned budget = ok (.Err (.Unresolved entry slab), updated)) :
    UnresolvedStop manifest owned start budget updated entry slab :=
  returned_meaning manifest bound owned start budget updated _ bounded admitted same called

theorem covered_strictly_below (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start stop : Nat) (admitted : PolygonCellGuard.Admitted bound)
    (same : OwnedPolygon.Correspondence bound owned) (covered : Covered manifest owned start stop) :
    ∀ index, start ≤ index → index < stop → ∀ slab, slab < bound.slabs.val.length →
      PolygonCellGuard.cellUpper bound (boundaryAt manifest index).cell slab <
        PolygonCellGuard.wordValue (boundaryAt manifest index).threshold.bits := by
  intro index lower upper
  obtain ⟨entry, before, after, original, called, positive, debit⟩ := covered index lower upper
  have decision := (cell_success bound owned admitted same _ _ _ _ _ called).2
  obtain ⟨inside, decoded, frames, accepted, valid, trace, bounded, strict⟩ :=
    PolygonCellGuard.decision_success_meaning bound _ _ none decision
  exact strict

theorem successful_original_reads (manifest : Manifest) (bound : PolygonBound) (owned : OwnedPolygonBound)
    (start : Std.Usize) (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (same : OwnedPolygon.Correspondence bound owned)
    (called : Manifest.check_owned_from manifest start owned budget = ok (.Ok (), updated)) :
    ∀ index, start.val ≤ index → index < manifest.count.val →
      ∃ (entry : Std.Usize) (before after : CellGuardBudget), entry.val = index ∧
        Array.index_usize manifest.entries entry = ok (boundaryAt manifest index) ∧
        OwnedPolygonBound.check_cell_guard owned (boundaryAt manifest index).cell
          (boundaryAt manifest index).threshold before = ok (.Ok none, after) ∧
        before.remaining.val + (index - start.val) = budget.remaining.val := by
  have passed := (successful_suffix manifest bound owned start budget updated bounded admitted same called).2.1
  intro index lower upper
  obtain ⟨entry, before, after, original, debit, checked⟩ := passed index lower upper
  exact ⟨entry, before, after, original,
    by simpa only [original] using read_boundary manifest entry (by omega), checked, debit⟩

theorem check_exhausted_entry (manifest : Manifest) (entry : Std.Usize)
    (owned : OwnedPolygonBound) (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (inside : entry.val < manifest.count.val) (empty : budget.remaining = 0#usize) :
    Manifest.check_owned_from manifest entry owned budget = ok (.Err (.Guard entry .Exhausted), budget) := by
  apply check_guard manifest entry owned budget budget .Exhausted inside (by omega)
  rw [OwnedPolygonBridge.check_agrees]
  exact OwnedPolygon.check_exhausted _ _ _ _ empty

end Navier.Verification.OwnedManifest

/-- info: 'Navier.Verification.OwnedManifest.check_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.check_terminal

/-- info: 'Navier.Verification.OwnedManifest.read_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.read_original

/-- info: 'Navier.Verification.OwnedManifest.trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.trace_called

/-- info: 'Navier.Verification.OwnedManifest.check_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.check_returned

/-- info: 'Navier.Verification.OwnedManifest.trace_frames_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.trace_frames_bound

/-- info: 'Navier.Verification.OwnedManifest.trace_frames_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.trace_frames_exact

/-- info: 'Navier.Verification.OwnedManifest.returned_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.returned_cursor

/-- info: 'Navier.Verification.OwnedManifest.trace_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.trace_meaning

/-- info: 'Navier.Verification.OwnedManifest.returned_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.returned_meaning

/-- info: 'Navier.Verification.OwnedManifest.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.check_spec

/-- info: 'Navier.Verification.OwnedManifest.covered_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.covered_empty

/-- info: 'Navier.Verification.OwnedManifest.covered_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.covered_append

/-- info: 'Navier.Verification.OwnedManifest.passed_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.passed_covered

/-- info: 'Navier.Verification.OwnedManifest.returned_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.returned_covered

/-- info: 'Navier.Verification.OwnedManifest.returned_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.returned_prefix

/-- info: 'Navier.Verification.OwnedManifest.successful_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.successful_suffix

/-- info: 'Navier.Verification.OwnedManifest.exhausted_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.exhausted_stop

/-- info: 'Navier.Verification.OwnedManifest.paid_guard_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.paid_guard_stop

/-- info: 'Navier.Verification.OwnedManifest.unresolved_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.unresolved_stop

/-- info: 'Navier.Verification.OwnedManifest.covered_strictly_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.covered_strictly_below

/-- info: 'Navier.Verification.OwnedManifest.successful_original_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.successful_original_reads

/-- info: 'Navier.Verification.OwnedManifest.check_exhausted_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedManifest.check_exhausted_entry
