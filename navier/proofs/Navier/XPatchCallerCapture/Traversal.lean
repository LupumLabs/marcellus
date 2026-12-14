import Navier.XPatchCallerCapture.TraversalFuns
import Navier.XPatchCallerCapture.Cell
import Aeneas.Std.RangeIter

/-! The emitted range advances in cell order. The returned sample prefix and
budget are threaded through every actual row, including the first refusal. -/

namespace Navier.XPatchCallerCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open Navier.Grid3 FaceTable
open NavierXPatchCallerCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress (StaggeredStress3)
open cartesian.stokes3.stress.patch (PatchTraction3Error prepare_cell prepare_cells prepare_cells_loop)
open cartesian.stokes3.stress.patch.arithmetic (Integer)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

noncomputable section

private abbrev Cursor := core.ops.range.Range Usize

abbrev Output := core.result.Result Integer PatchTraction3Error × Columns × Stokes3Budget

private theorem unroll (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (axis : Usize) (cursor : Cursor) (samples : Columns) (budget : Stokes3Budget) (pressure : Integer) :
    prepare_cells_loop normalCall shearCall stress cursor axis samples budget pressure =
      match prepare_cells_loop.body normalCall shearCall stress axis cursor samples budget pressure with
      | .ok (.cont (next, grown, after, updated)) =>
        prepare_cells_loop normalCall shearCall stress next axis grown after updated
      | .ok (.done returned) => ok returned
      | .fail error => .fail error
      | .div => .div := by
  unfold prepare_cells_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases prepare_cells_loop.body normalCall shearCall stress axis cursor samples budget pressure with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done returned => rfl
    | cont state =>
      rcases state with ⟨next, grown, after, updated⟩
      rfl

/-- Consecutive actual preparation calls with returned budgets. A refused cell
can already have appended its sample column when the pressure debit refused. -/
inductive Preparation (normalCall shearCall : StressRead) (stress : StaggeredStress3) (axis stop : Usize) :
    Usize → Columns → Stokes3Budget → Integer → Output → Prop where
  | finished (cell : Usize) (samples : Columns) (budget : Stokes3Budget) (pressure : Integer)
      (finishedRange : stop.val ≤ cell.val) :
      Preparation normalCall shearCall stress axis stop cell samples budget pressure (.Ok pressure, samples, budget)
  | refused (cell : Usize) (samples grown : Columns) (budget after : Stokes3Budget)
      (pressure : Integer) (reason : PatchTraction3Error) (inside : cell.val < stop.val)
      (called : prepare_cell normalCall shearCall stress axis cell samples pressure budget =
        ok (.Err reason, grown, after)) :
      Preparation normalCall shearCall stress axis stop cell samples budget pressure (.Err reason, grown, after)
  | advanced (cell next : Usize) (samples grown : Columns) (budget after : Stokes3Budget)
      (pressure updated : Integer) (out : Output) (inside : cell.val < stop.val)
      (called : prepare_cell normalCall shearCall stress axis cell samples pressure budget =
        ok (.Ok updated, grown, after))
      (increment : next.val = cell.val + 1)
      (rest : Preparation normalCall shearCall stress axis stop next grown after updated out) :
      Preparation normalCall shearCall stress axis stop cell samples budget pressure out

private theorem loop_trace (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (axis : Usize) (cursor : Cursor) (samples : Columns) (budget : Stokes3Budget)
    (pressure : Integer) (out : Output)
    (actual : prepare_cells_loop normalCall shearCall stress cursor axis samples budget pressure = ok out) :
    Preparation normalCall shearCall stress axis cursor.end cursor.start samples budget pressure out := by
  have byRemaining : ∀ count : Nat, ∀ (range : Cursor) (initialSamples : Columns) (remaining : Stokes3Budget)
      (prior : Integer), range.end.val - range.start.val = count →
      prepare_cells_loop normalCall shearCall stress range axis initialSamples remaining prior = ok out →
      Preparation normalCall shearCall stress axis range.end range.start initialSamples remaining prior out := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count smaller =>
      intro range initialSamples remaining prior countEq run
      rw [unroll] at run
      by_cases inside : range.start.val < range.end.val
      · obtain ⟨⟨item, next⟩, nextCall, itemEq, increment, endEq⟩ :=
          spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range inside)
        subst item
        let resume : Output → Result (ControlFlow (Cursor × Columns × Stokes3Budget × Integer) Output) :=
          fun (status, grown, after) => do
            let flow ← core.result.Result.Insts.CoreOpsTry.branch status
            match flow with
            | .Continue updated => ok (.cont (next, grown, after, updated))
            | .Break residual =>
              let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Integer (core.convert.FromSame PatchTraction3Error) residual
              ok (.done (refused, grown, after))
        have activeBody :
            prepare_cells_loop.body normalCall shearCall stress axis range initialSamples remaining prior =
              (do
                let event ← prepare_cell normalCall shearCall stress axis range.start initialSamples prior remaining
                resume event) := by
          unfold prepare_cells_loop.body
          rw [nextCall]
          rfl
        rw [activeBody] at run
        cases called : prepare_cell normalCall shearCall stress axis range.start initialSamples prior remaining with
        | fail err =>
          rw [called] at run
          cases run
        | div =>
          rw [called] at run
          cases run
        | ok event =>
          obtain ⟨result, grown, after⟩ := event
          rw [called] at run
          cases result with
          | Err reason =>
            change ok (core.result.Result.Err reason, grown, after) = ok out at run
            have same := Result.ok.inj run
            subst out
            exact Preparation.refused _ _ _ _ _ _ _ inside called
          | Ok updated =>
            change prepare_cells_loop normalCall shearCall stress next axis grown after updated = ok out at run
            have less : next.end.val - next.start.val < count := by rw [endEq, increment]; omega
            have tail := smaller _ less next grown after updated rfl run
            rw [endEq] at tail
            exact Preparation.advanced _ _ _ _ _ _ _ _ _ inside called increment tail
      · obtain ⟨⟨item, next⟩, nextCall, itemEq, rangeEq⟩ :=
          spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range (Nat.le_of_not_gt inside))
        subst item next
        simp only [prepare_cells_loop.body, nextCall, bind_tc_ok] at run
        have same := Result.ok.inj run
        subst out
        exact Preparation.finished _ _ _ _ (Nat.le_of_not_gt inside)
  exact byRemaining _ cursor samples budget pressure rfl actual

/-- The actual initializer starts at cell zero and the emitted zero register.
Every ordinary return is either complete or has stopped at the first refused cell. -/
theorem prepare_cells_trace (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (axis stop : Usize) (samples : Columns) (budget : Stokes3Budget) (out : Output)
    (actual : prepare_cells normalCall shearCall stress axis stop samples budget = ok out) :
    Preparation normalCall shearCall stress axis stop 0#usize samples budget PressureSum.initial out := by
  change prepare_cells_loop normalCall shearCall stress {start := 0#usize, «end» := stop}
    axis samples budget PressureSum.initial = ok out at actual
  exact loop_trace normalCall shearCall stress axis _ samples budget PressureSum.initial out actual

private theorem pressure_sweep (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (start : Usize) (samples : Columns) (budget : Stokes3Budget) (prior : Integer) (out : Output)
    (trace : Preparation normalCall shearCall stress 0#usize (ownerLayout stress).cells start samples budget prior out)
    (startBound : start.val ≤ (ownerLayout stress).cells.val) (prefixLength : samples.val.length = start.val)
    (pressure : Integer) (passed : out.1 = .Ok pressure) :
    out.2.1.val.length = (ownerLayout stress).cells.val ∧
      PressureSum.accumulate (((List.finRange (ownerLayout stress).cells.val).drop start.val).map
        (pressureWord stress length)) prior = ok (.Ok pressure) := by
  induction trace with
  | finished cell samples budget prior finishedRange =>
    have count : cell.val = (ownerLayout stress).cells.val := Nat.le_antisymm startBound finishedRange
    have noneLeft : (List.finRange (ownerLayout stress).cells.val).drop cell.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_finRange, count])
    have same : prior = pressure := core.result.Result.Ok.inj passed
    exact ⟨prefixLength.trans count, by simp only [noneLeft, List.map_nil, PressureSum.accumulate, same]⟩
  | refused cell samples grown budget after prior error inside called =>
    cases passed
  | advanced cell next samples grown budget after prior updated out inside called increment rest induction =>
    let current : Cells (ownerLayout stress) := ⟨cell.val, inside⟩
    have source : wordOfFin (ownerLayout stress).cells current = cell :=
      UScalar.eq_of_val_eq (wordOfFin_val _ _)
    obtain ⟨normal, shear, afterNormal, afterShear, normalRead, shearRead, added,
      charged, summed, finite, value⟩ :=
      prepare_cell_successful normalCall shearCall stress length current samples grown prior updated budget after
        prefixLength (source.symm ▸ called)
    have nextLength : grown.val.length = next.val := by
      rw [added, List.length_append, prefixLength, increment]
      rfl
    have nextBound : next.val ≤ (ownerLayout stress).cells.val := by omega
    obtain ⟨finalLength, finished⟩ := induction nextBound nextLength passed
    have order : (List.finRange (ownerLayout stress).cells.val).drop cell.val =
        current :: (List.finRange (ownerLayout stress).cells.val).drop next.val := by
      rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using inside),
        List.getElem_finRange, increment]
      rfl
    exact ⟨finalLength, by simp only [order, List.map_cons, PressureSum.accumulate, SuccessfulCall.rustThen_eq,
      summed, bind_tc_ok, finished]⟩

/-- A successful X scan visits exactly the owner grid's complete cell range.
Its returned sample vector has one column per cell, and its signed pressure
register is the checked fold over the owner frame's original words in that order. -/
theorem prepare_cells_successful (normalCall shearCall : StressRead) (stress : StaggeredStress3)
    (length : stress.frame.pressure.values.val.length = (ownerLayout stress).cells.val)
    (samples grown : Columns) (budget after : Stokes3Budget) (pressure : Integer)
    (empty : samples.val = [])
    (actual : prepare_cells normalCall shearCall stress 0#usize (ownerLayout stress).cells samples budget =
      ok (.Ok pressure, grown, after)) :
    Preparation normalCall shearCall stress 0#usize (ownerLayout stress).cells 0#usize
      samples budget PressureSum.initial (.Ok pressure, grown, after) ∧
    grown.val.length = (ownerLayout stress).cells.val ∧
    PressureSum.accumulate (List.ofFn (pressureWord stress length)) PressureSum.initial = ok (.Ok pressure) := by
  have trace := prepare_cells_trace normalCall shearCall stress _ _ _ _ _ actual
  obtain ⟨fullLength, exact⟩ := pressure_sweep normalCall shearCall stress length _ _ _ _ _ trace
    (by change 0 ≤ (ownerLayout stress).cells.val; omega) (by rw [empty]; rfl) pressure rfl
  refine ⟨trace, fullLength, ?_⟩
  change PressureSum.accumulate (((List.finRange (ownerLayout stress).cells.val).drop 0).map
    (pressureWord stress length)) PressureSum.initial = ok (.Ok pressure) at exact
  simpa only [List.drop_zero, List.finRange, List.map_ofFn, Function.comp_def] using exact

end
end Navier.XPatchCallerCapture

/-- info: 'Navier.XPatchCallerCapture.prepare_cells_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cells_trace

/-- info: 'Navier.XPatchCallerCapture.prepare_cells_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerCapture.prepare_cells_successful
