import Navier.Arithmetic.PolygonConstruction

/-!
The emitted manifest helper checks original entries in ascending absolute order
against one immutable polygon bound. Its trace records actual paid cell-guard
calls; numerical meaning comes from `PolygonCellGuard`, not another executor.
Manifest shape, constructed-bound admission and owning-caller provenance remain
separate obligations.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.ManifestGuard

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The owning caller admits between one and 64 original manifest entries. -/
structure Admitted (manifest : Manifest) : Prop where
  nonempty : 1 ≤ manifest.count.val
  bounded : manifest.count.val ≤ 64

def boundaryAt (manifest : Manifest) (index : Nat) : CellDelayBoundary :=
  (manifest.entries.val[index]?).getD ⟨0#usize, ⟨0#u64, binary64.Finite.ZERO⟩⟩

private theorem read_boundary (manifest : Manifest) (entry : Std.Usize)
    (inside : entry.val < 64) :
    Array.index_usize manifest.entries entry = ok (boundaryAt manifest entry.val) := by
  obtain ⟨boundary, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec manifest.entries entry (by scalar_tac))
  have in_array : entry.val < manifest.entries.val.length := by
    rw [manifest.entries.property]
    exact inside
  simpa only [boundaryAt, List.getElem?_eq_getElem in_array, Option.getD_some, same] using called

theorem check_from_terminal (manifest : Manifest) (entry : Std.Usize)
    (bound : PolygonBound) (budget : CellGuardBudget) (finished : entry ≥ manifest.count) :
    Manifest.check_from manifest entry bound budget = ok (.Ok (), budget) := by
  rw [Manifest.check_from.eq_def]
  simp only [if_pos finished]

private theorem check_from_guard (manifest : Manifest) (entry : Std.Usize)
    (bound : PolygonBound) (budget updated : CellGuardBudget) (error : CellGuardError)
    (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Err error, updated)) :
    Manifest.check_from manifest entry bound budget = ok (.Err (.Guard entry error), updated) := by
  rw [Manifest.check_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, bind_tc_ok]

private theorem check_from_unresolved (manifest : Manifest) (entry : Std.Usize)
    (bound : PolygonBound) (budget updated : CellGuardBudget) (report : PolygonCellGuard)
    (slab : Std.Usize) (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated))
    (conclusion : PolygonCellGuard.impl.conclusion report = ok .Unresolved)
    (unresolved : PolygonCellGuard.unresolved_slab report = ok (some slab)) :
    Manifest.check_from manifest entry bound budget = ok (.Err (.Unresolved entry slab), updated) := by
  rw [Manifest.check_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, conclusion, unresolved,
    core.option.Option.unwrap, ofOption, bind_tc_ok]

private theorem check_from_next (manifest : Manifest) (entry next : Std.Usize)
    (bound : PolygonBound) (budget updated : CellGuardBudget) (report : PolygonCellGuard)
    (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
    (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated))
    (conclusion : PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow)
    (increment : entry + 1#usize = ok next) :
    Manifest.check_from manifest entry bound budget = Manifest.check_from manifest next bound updated := by
  rw [Manifest.check_from.eq_def]
  simp! only [if_neg (show ¬entry ≥ manifest.count by scalar_tac),
    read_boundary manifest entry slot, called, conclusion, increment, bind_tc_ok]

/-- Every frame uses the original boundary, same bound and previous returned budget. -/
inductive Trace (manifest : Manifest) (bound : PolygonBound) : Std.Usize → CellGuardBudget →
    core.result.Result Unit ManifestCheckError → CellGuardBudget → Nat → Prop
  | terminal (entry : Std.Usize) (budget : CellGuardBudget) (finished : entry ≥ manifest.count) :
      Trace manifest bound entry budget (.Ok ()) budget 1
  | guard (entry : Std.Usize) (budget updated : CellGuardBudget) (error : CellGuardError)
      (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Err error, updated)) :
      Trace manifest bound entry budget (.Err (.Guard entry error)) updated 1
  | unresolved (entry : Std.Usize) (budget updated : CellGuardBudget) (report : PolygonCellGuard)
      (slab : Std.Usize) (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated))
      (conclusion : PolygonCellGuard.impl.conclusion report = ok .Unresolved)
      (unresolved : PolygonCellGuard.unresolved_slab report = ok (some slab)) :
      Trace manifest bound entry budget (.Err (.Unresolved entry slab)) updated 1
  | next (entry next : Std.Usize) (budget updated : CellGuardBudget) (report : PolygonCellGuard)
      (returned : core.result.Result Unit ManifestCheckError) (final : CellGuardBudget) (frames : Nat)
      (inside : entry.val < manifest.count.val) (slot : entry.val < 64)
      (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated))
      (conclusion : PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow)
      (increment : entry + 1#usize = ok next) (advanced : next.val = entry.val + 1)
      (rest : Trace manifest bound next updated returned final frames) :
      Trace manifest bound entry budget returned final (frames + 1)

theorem trace_called (manifest : Manifest) (bound : PolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat)
    (trace : Trace manifest bound entry budget returned updated frames) :
    Manifest.check_from manifest entry bound budget = ok (returned, updated) := by
  induction trace with
  | terminal entry budget finished => exact check_from_terminal manifest entry bound budget finished
  | guard entry budget updated error inside slot called =>
    exact check_from_guard manifest entry bound budget updated error inside slot called
  | unresolved entry budget updated report slab inside slot called conclusion unresolved =>
    exact check_from_unresolved manifest entry bound budget updated report slab inside slot called conclusion unresolved
  | next entry next budget updated report returned final frames inside slot called conclusion increment advanced rest ih =>
    exact (check_from_next manifest entry next bound budget updated report inside slot called conclusion increment).trans ih

theorem trace_frames_bound (manifest : Manifest) (bound : PolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat)
    (trace : Trace manifest bound entry budget returned updated frames) :
    frames ≤ manifest.count.val - entry.val + 1 := by
  induction trace with
  | terminal => omega
  | guard => omega
  | unresolved => omega
  | next entry next budget updated report returned final frames inside slot called conclusion increment advanced rest ih => omega

def FramesExact (manifest : Manifest) (start : Std.Usize)
    (returned : core.result.Result Unit ManifestCheckError) (frames : Nat) : Prop :=
  match returned with
  | .Ok _ => frames = manifest.count.val - start.val + 1
  | .Err (.Guard entry _) | .Err (.Unresolved entry _) =>
      start.val ≤ entry.val ∧ entry.val < manifest.count.val ∧ frames = entry.val - start.val + 1

theorem trace_frames_exact (manifest : Manifest) (bound : PolygonBound) (entry : Std.Usize)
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
  | unresolved entry budget updated report slab inside slot called conclusion unresolved =>
    exact ⟨Nat.le_refl _, inside, by omega⟩
  | next entry next budget updated report returned final frames inside slot called conclusion increment advanced rest ih =>
    cases returned with
    | Ok value =>
      change frames = manifest.count.val - next.val + 1 at ih
      change frames + 1 = manifest.count.val - entry.val + 1
      omega
    | Err error =>
      cases error <;> exact ⟨by have lower := ih.1; omega, ih.2.1,
        by have lower := ih.1; have exact_frames := ih.2.2; omega⟩

theorem check_from_spec (manifest : Manifest) (entry : Std.Usize) (bound : PolygonBound)
    (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) :
    ∃ returned updated frames,
      Manifest.check_from manifest entry bound budget = ok (returned, updated) ∧
      Trace manifest bound entry budget returned updated frames ∧ frames ≤ 65 := by
  generalize remaining_eq : manifest.count.val - entry.val = remaining
  induction remaining using Nat.strong_induction_on generalizing entry budget with
  | h remaining ih =>
    by_cases finished : entry ≥ manifest.count
    · have trace := Trace.terminal (manifest := manifest) (bound := bound) entry budget finished
      exact ⟨.Ok (), budget, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
    have inside : entry.val < manifest.count.val := by scalar_tac
    have slot : entry.val < 64 := by omega
    obtain ⟨checked, called, _⟩ := spec_imp_exists
      (PolygonCellGuard.check_spec bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold budget admitted)
    rcases checked with ⟨result, updated⟩
    cases result with
    | Err error =>
      have trace := Trace.guard (manifest := manifest) (bound := bound) entry budget updated error inside slot called
      exact ⟨_, _, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
    | Ok report =>
      have readout := (PolygonCellGuard.successful_observers _ _ _ _ _ _ called).2
      cases unresolved_eq : report.unresolved with
      | some slab =>
        have unresolved : PolygonCellGuard.unresolved_slab report = ok (some slab) := by
          simpa only [unresolved_eq] using readout.unresolved_read
        have conclusion := (PolygonCellGuard.successful_conclusion _ _ _ _ _ _ called).2.mpr ⟨slab, unresolved⟩
        have trace := Trace.unresolved (manifest := manifest) (bound := bound) entry budget updated report slab
          inside slot called conclusion unresolved
        exact ⟨_, _, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
      | none =>
        have resolved : PolygonCellGuard.unresolved_slab report = ok none := by
          simpa only [unresolved_eq] using readout.unresolved_read
        have conclusion := (PolygonCellGuard.successful_conclusion _ _ _ _ _ _ called).1.mpr resolved
        have large : 64 ≤ Std.Usize.max := by scalar_tac
        obtain ⟨next, increment, arithmetic⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := entry) (y := 1#usize)
            (by change entry.val + 1 ≤ Std.Usize.max; omega))
        have advanced : next.val = entry.val + 1 := by scalar_tac
        obtain ⟨returned, final, frames, rest_called, rest, _⟩ :=
          ih (manifest.count.val - next.val) (by omega) next updated rfl
        have trace := Trace.next (manifest := manifest) (bound := bound) entry next budget updated report
          returned final frames inside slot called conclusion increment advanced rest
        exact ⟨returned, final, frames + 1, trace_called _ _ _ _ _ _ _ trace, trace,
          le_trans (trace_frames_bound _ _ _ _ _ _ _ trace) (by omega)⟩

theorem check_bound_spec (manifest : Manifest) (bound : PolygonBound) (budget : CellGuardBudget)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound) :
    ∃ returned updated frames,
      Manifest.check_bound manifest bound budget = ok (returned, updated) ∧
      Trace manifest bound 0#usize budget returned updated frames ∧ frames ≤ 65 := by
  simpa only [Manifest.check_bound] using check_from_spec manifest 0#usize bound budget bounded admitted

theorem check_bound_no_runtime_failure (manifest : Manifest) (bound : PolygonBound)
    (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) (error : Aeneas.Std.Error) :
    Manifest.check_bound manifest bound budget ≠ .fail error := by
  obtain ⟨returned, updated, frames, called, _, _⟩ := check_bound_spec manifest bound budget bounded admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem check_bound_no_divergence (manifest : Manifest) (bound : PolygonBound)
    (budget : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound) : Manifest.check_bound manifest bound budget ≠ .div := by
  obtain ⟨returned, updated, frames, called, _, _⟩ := check_bound_spec manifest bound budget bounded admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

/-- A prefix contains actual successful calls at every original absolute index. -/
def Passed (manifest : Manifest) (bound : PolygonBound) (start stop : Nat)
    (budget : CellGuardBudget) : Prop :=
  ∀ index, start ≤ index → index < stop →
    ∃ (entry : Std.Usize) (before after : CellGuardBudget) (report : PolygonCellGuard),
      entry.val = index ∧ before.remaining.val + (index - start) = budget.remaining.val ∧
      PolygonBound.check_cell_guard bound (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold before = ok (.Ok report, after) ∧
      PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow ∧
      PolygonCellGuard.Readout bound (boundaryAt manifest index).cell
        (boundaryAt manifest index).threshold report

private theorem passed_empty (manifest : Manifest) (bound : PolygonBound)
    (start : Nat) (budget : CellGuardBudget) : Passed manifest bound start start budget := by
  intro index lower upper
  omega

private theorem passed_next (manifest : Manifest) (bound : PolygonBound) (entry next : Std.Usize)
    (budget updated : CellGuardBudget) (report : PolygonCellGuard) (stop : Nat)
    (advanced : next.val = entry.val + 1)
    (called : PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold budget = ok (.Ok report, updated))
    (conclusion : PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow)
    (rest : Passed manifest bound next.val stop updated) :
    Passed manifest bound entry.val stop budget := by
  have observed := PolygonCellGuard.successful_observers _ _ _ _ _ _ called
  intro index lower upper
  by_cases current : index = entry.val
  · subst index
    exact ⟨entry, budget, updated, report, rfl, by omega, called, conclusion, observed.2⟩
  · obtain ⟨checked, before, after, report, original, paid, called, conclusion, readout⟩ :=
      rest index (by omega) upper
    exact ⟨checked, before, after, report, original, by omega, called, conclusion, readout⟩

/-- An unpaid exhaustion and a paid numerical/validation refusal retain different debits. -/
structure GuardStop (manifest : Manifest) (bound : PolygonBound) (start : Std.Usize)
    (budget updated : CellGuardBudget) (entry : Std.Usize) (error : CellGuardError) : Prop where
  after_start : start.val ≤ entry.val
  original : entry.val < manifest.count.val
  earlier : Passed manifest bound start.val entry.val budget
  failed : ∃ before,
    before.remaining.val + (entry.val - start.val) = budget.remaining.val ∧
    PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold before = ok (.Err error, updated) ∧
    ((before.remaining = 0#usize ∧ error = .Exhausted ∧ updated = before ∧
        updated.remaining.val + (entry.val - start.val) = budget.remaining.val) ∨
      (0 < before.remaining.val ∧
        updated.remaining.val + (entry.val - start.val) + 1 = budget.remaining.val ∧
        PolygonCellGuard.Decision bound (boundaryAt manifest entry.val).cell
          (boundaryAt manifest entry.val).threshold (.Err error)))

/-- The first unresolved entry retains its debit and its own earliest unresolved slab. -/
structure UnresolvedStop (manifest : Manifest) (bound : PolygonBound) (start : Std.Usize)
    (budget updated : CellGuardBudget) (entry slab : Std.Usize) : Prop where
  after_start : start.val ≤ entry.val
  original : entry.val < manifest.count.val
  earlier : Passed manifest bound start.val entry.val budget
  failed : ∃ before report,
    before.remaining.val + (entry.val - start.val) = budget.remaining.val ∧
    PolygonBound.check_cell_guard bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold before = ok (.Ok report, updated) ∧
    PolygonCellGuard.Readout bound (boundaryAt manifest entry.val).cell
      (boundaryAt manifest entry.val).threshold report ∧
    PolygonCellGuard.impl.conclusion report = ok .Unresolved ∧
    PolygonCellGuard.unresolved_slab report = ok (some slab)
  debit : updated.remaining.val + (entry.val - start.val) + 1 = budget.remaining.val
  slab_inside : slab.val < bound.slabs.val.length
  contact : PolygonCellGuard.wordValue (boundaryAt manifest entry.val).threshold.bits ≤
    PolygonCellGuard.cellUpper bound (boundaryAt manifest entry.val).cell slab.val
  earlier_slabs : ∀ index, index < slab.val →
    PolygonCellGuard.cellUpper bound (boundaryAt manifest entry.val).cell index <
      PolygonCellGuard.wordValue (boundaryAt manifest entry.val).threshold.bits

def Meaning (manifest : Manifest) (bound : PolygonBound) (start : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) : Prop :=
  match returned with
  | .Ok _ => updated.remaining.val + (manifest.count.val - start.val) = budget.remaining.val ∧
      Passed manifest bound start.val manifest.count.val budget
  | .Err (.Guard entry error) => GuardStop manifest bound start budget updated entry error
  | .Err (.Unresolved entry slab) => UnresolvedStop manifest bound start budget updated entry slab

theorem trace_meaning (manifest : Manifest) (bound : PolygonBound) (entry : Std.Usize)
    (budget : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (updated : CellGuardBudget) (frames : Nat) (admitted : PolygonCellGuard.Admitted bound)
    (trace : Trace manifest bound entry budget returned updated frames) :
    Meaning manifest bound entry budget returned updated := by
  induction trace with
  | terminal entry budget finished =>
    have finished_val : manifest.count.val ≤ entry.val := by scalar_tac
    refine ⟨by omega, ?_⟩
    intro index lower upper
    omega
  | guard entry budget updated error inside slot called =>
    refine ⟨Nat.le_refl _, inside, passed_empty _ _ _ _, budget, by omega, called, ?_⟩
    by_cases empty : budget.remaining = 0#usize
    · have same := (PolygonCellGuard.check_exhausted _ _ _ _ empty).symm.trans called
      have identities : error = .Exhausted ∧ updated = budget := by
        simpa only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] using same.symm
      exact Or.inl ⟨empty, identities.1, identities.2, by rw [identities.2]; omega⟩
    · have positive : 0 < budget.remaining.val := by scalar_tac
      have refused := PolygonCellGuard.refusal_keeps_debit _ _ _ _ _ _ admitted positive called
      exact Or.inr ⟨positive, by omega, refused.2⟩
  | unresolved entry budget updated report slab inside slot called conclusion unresolved =>
    have observed := PolygonCellGuard.successful_observers _ _ _ _ _ _ called
    have first := PolygonCellGuard.check_earliest_unresolved _ _ _ _ _ _ _ admitted called unresolved
    exact ⟨Nat.le_refl _, inside, passed_empty _ _ _ _,
      ⟨budget, report, by omega, called, observed.2, conclusion, unresolved⟩,
      by omega, first.1, first.2.1, first.2.2⟩
  | next entry next budget updated report returned final frames inside slot called conclusion increment advanced rest ih =>
    have debit := (PolygonCellGuard.successful_observers _ _ _ _ _ _ called).1
    cases returned with
    | Ok value =>
      exact ⟨by have paid := ih.1; omega,
        passed_next _ _ _ _ _ _ _ _ advanced called conclusion ih.2⟩
    | Err error =>
      cases error with
      | Guard failed error =>
        refine ⟨by have after_start := ih.after_start; omega, ih.original,
          passed_next _ _ _ _ _ _ _ _ advanced called conclusion ih.earlier, ?_⟩
        obtain ⟨before, prefix_debit, failed_call, outcome⟩ := ih.failed
        refine ⟨before, by have after_start := ih.after_start; omega, failed_call, ?_⟩
        rcases outcome with unpaid | paid
        · exact Or.inl ⟨unpaid.1, unpaid.2.1, unpaid.2.2.1,
            by have after_start := ih.after_start; have spent := unpaid.2.2.2; omega⟩
        · exact Or.inr ⟨paid.1,
            by have after_start := ih.after_start; have spent := paid.2.1; omega, paid.2.2⟩
      | Unresolved failed slab =>
        refine ⟨by have after_start := ih.after_start; omega, ih.original,
          passed_next _ _ _ _ _ _ _ _ advanced called conclusion ih.earlier, ?_,
          by have after_start := ih.after_start; have spent := ih.debit; omega,
          ih.slab_inside, ih.contact, ih.earlier_slabs⟩
        obtain ⟨before, failed_report, prefix_debit, failed_call, readout, failed_conclusion, unresolved⟩ := ih.failed
        exact ⟨before, failed_report, by have after_start := ih.after_start; omega,
          failed_call, readout, failed_conclusion, unresolved⟩

theorem check_bound_meaning (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (returned : core.result.Result Unit ManifestCheckError)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (returned, updated)) :
    Meaning manifest bound 0#usize budget returned updated := by
  obtain ⟨actual, final, frames, actual_call, trace, _⟩ := check_bound_spec manifest bound budget bounded admitted
  have identities : actual = returned ∧ final = updated := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using actual_call.symm.trans called
  rcases identities with ⟨rfl, rfl⟩
  exact trace_meaning _ _ _ _ _ _ _ admitted trace

theorem passed_strictly_below (manifest : Manifest) (bound : PolygonBound) (start stop : Nat)
    (budget : CellGuardBudget) (admitted : PolygonCellGuard.Admitted bound)
    (passed : Passed manifest bound start stop budget) :
    ∀ index, start ≤ index → index < stop → ∀ slab, slab < bound.slabs.val.length →
      PolygonCellGuard.cellUpper bound (boundaryAt manifest index).cell slab <
        PolygonCellGuard.wordValue (boundaryAt manifest index).threshold.bits := by
  intro index lower upper
  obtain ⟨entry, before, after, report, original, debit, called, conclusion, readout⟩ := passed index lower upper
  exact PolygonCellGuard.check_strictly_below _ _ _ _ _ _ admitted called
    ((PolygonCellGuard.successful_conclusion _ _ _ _ _ _ called).1.mp conclusion)

theorem successful_all_original_entries (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Ok (), updated)) :
    updated.remaining.val + manifest.count.val = budget.remaining.val ∧
      Passed manifest bound 0 manifest.count.val budget ∧
      ∀ index, index < manifest.count.val → ∀ slab, slab < bound.slabs.val.length →
        PolygonCellGuard.cellUpper bound (boundaryAt manifest index).cell slab <
          PolygonCellGuard.wordValue (boundaryAt manifest index).threshold.bits := by
  have meaning := check_bound_meaning _ _ _ _ _ bounded admitted called
  refine ⟨?_, meaning.2, ?_⟩
  · have debit := meaning.1
    change updated.remaining.val + (manifest.count.val - 0) = budget.remaining.val at debit
    simpa only [Nat.sub_zero] using debit
  intro index inside
  exact passed_strictly_below _ _ _ _ _ admitted meaning.2 index (Nat.zero_le _) inside

theorem first_guard_refusal (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (entry : Std.Usize) (error : CellGuardError)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Err (.Guard entry error), updated)) :
    GuardStop manifest bound 0#usize budget updated entry error :=
  check_bound_meaning _ _ _ _ _ bounded admitted called

theorem first_unresolved_entry_and_slab (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (entry slab : Std.Usize)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Err (.Unresolved entry slab), updated)) :
    UnresolvedStop manifest bound 0#usize budget updated entry slab :=
  check_bound_meaning _ _ _ _ _ bounded admitted called

private theorem decision_not_exhausted (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) :
    ¬PolygonCellGuard.Decision bound cell threshold (.Err .Exhausted) := by
  intro checked
  cases checked with
  | suffix inside decoded accepted returned frames trace bounded =>
    have impossible := PolygonCellGuard.trace_meaning _ _ _ _ _ _ _ trace
    cases impossible

theorem exhaustion_exact_debit (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (entry : Std.Usize)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Err (.Guard entry .Exhausted), updated)) :
    entry.val < manifest.count.val ∧ updated.remaining = 0#usize ∧
      budget.remaining.val = entry.val ∧ Passed manifest bound 0 entry.val budget := by
  have stopped := first_guard_refusal _ _ _ _ _ _ bounded admitted called
  obtain ⟨before, prefix_debit, failed_call, outcome⟩ := stopped.failed
  rcases outcome with unpaid | paid
  · have empty : updated.remaining = 0#usize := by rw [unpaid.2.2.1, unpaid.1]
    exact ⟨stopped.original, empty, by
      have spent := unpaid.2.2.2
      change updated.remaining.val + (entry.val - 0) = budget.remaining.val at spent
      have zero : updated.remaining.val = 0 := by scalar_tac
      omega, stopped.earlier⟩
  · exact False.elim (decision_not_exhausted _ _ _ paid.2.2)

theorem paid_refusal_exact_debit (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (entry : Std.Usize) (error : CellGuardError)
    (bounded : manifest.count.val ≤ 64) (admitted : PolygonCellGuard.Admitted bound)
    (available : entry.val < budget.remaining.val)
    (called : Manifest.check_bound manifest bound budget = ok (.Err (.Guard entry error), updated)) :
    updated.remaining.val + entry.val + 1 = budget.remaining.val ∧
      PolygonCellGuard.Decision bound (boundaryAt manifest entry.val).cell
        (boundaryAt manifest entry.val).threshold (.Err error) := by
  have stopped := first_guard_refusal _ _ _ _ _ _ bounded admitted called
  obtain ⟨before, prefix_debit, failed_call, outcome⟩ := stopped.failed
  change before.remaining.val + (entry.val - 0) = budget.remaining.val at prefix_debit
  rcases outcome with unpaid | paid
  · have zero : before.remaining.val = 0 := by scalar_tac
    omega
  · refine ⟨?_, paid.2.2⟩
    have spent := paid.2.1
    change updated.remaining.val + (entry.val - 0) + 1 = budget.remaining.val at spent
    simpa only [Nat.sub_zero] using spent

theorem successful_original_reads (manifest : Manifest) (bound : PolygonBound)
    (budget updated : CellGuardBudget) (bounded : manifest.count.val ≤ 64)
    (admitted : PolygonCellGuard.Admitted bound)
    (called : Manifest.check_bound manifest bound budget = ok (.Ok (), updated)) :
    ∀ index, index < manifest.count.val →
      ∃ (entry : Std.Usize) (before after : CellGuardBudget) (report : PolygonCellGuard),
        entry.val = index ∧
        Array.index_usize manifest.entries entry = ok (boundaryAt manifest index) ∧
        PolygonBound.check_cell_guard bound (boundaryAt manifest index).cell
          (boundaryAt manifest index).threshold before = ok (.Ok report, after) ∧
        PolygonCellGuard.Readout bound (boundaryAt manifest index).cell
          (boundaryAt manifest index).threshold report := by
  have passed := (successful_all_original_entries _ _ _ _ bounded admitted called).2.1
  intro index inside
  obtain ⟨entry, before, after, report, original, debit, checked, conclusion, readout⟩ :=
    passed index (Nat.zero_le _) inside
  exact ⟨entry, before, after, report, original,
    by simpa only [original] using read_boundary manifest entry (by omega), checked, readout⟩

theorem constructed_bound_check_spec (manifest : Manifest) (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (construction_budget construction_updated : PolygonBudget) (bound : PolygonBound)
    (budget : CellGuardBudget) (shape : Admitted manifest) (cells : model.source.val.length ≤ 64)
    (constructed : Periodic.polygon model slabs inherited construction_budget = ok (.Ok bound, construction_updated)) :
    ∃ returned updated frames,
      Manifest.check_bound manifest bound budget = ok (returned, updated) ∧
      Trace manifest bound 0#usize budget returned updated frames ∧ frames ≤ 65 ∧
      Meaning manifest bound 0#usize budget returned updated := by
  have admitted := PolygonConstruction.public_successful_guard_admission _ _ _ _ _ _ cells constructed
  obtain ⟨returned, updated, frames, called, trace, bounded⟩ := check_bound_spec _ _ _ shape.bounded admitted
  exact ⟨returned, updated, frames, called, trace, bounded, trace_meaning _ _ _ _ _ _ _ admitted trace⟩

end Navier.SourceProofs.Arithmetic.ManifestGuard

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_from_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_from_terminal

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.trace_frames_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.trace_frames_bound

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.trace_frames_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.trace_frames_exact

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_from_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.trace_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.trace_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.check_bound_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.passed_strictly_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.passed_strictly_below

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.successful_all_original_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.successful_all_original_entries

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.first_guard_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.first_guard_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.first_unresolved_entry_and_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.first_unresolved_entry_and_slab

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.exhaustion_exact_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.exhaustion_exact_debit

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.paid_refusal_exact_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.paid_refusal_exact_debit

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.successful_original_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.successful_original_reads

/-- info: 'Navier.SourceProofs.Arithmetic.ManifestGuard.constructed_bound_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ManifestGuard.constructed_bound_check_spec
