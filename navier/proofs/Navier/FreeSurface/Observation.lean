import Navier.FreeSurface.ObservationArithmetic
import Navier.FreeSurface.Boundary
import Navier.FreeSurface.Success

/-! The emitted observing owner and its actual producer calls. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurface.Observation

open NavierFreeSurfaceObservationSource
abbrev History := free_surface.observation.History
abbrev Request := free_surface.observation.Request
abbrev Reading := free_surface.observation.Reading
abbrev Accuracy := free_surface.observation.Accuracy

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem bind_returned {α β : Type} (first : Result α)
    (next : α → Result β) (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

theorem new_exact (producer : free_surface.Producer) (shutter : free_surface.observation.Shutter) :
    free_surface.observation.History.new producer shutter = ok
      ⟨producer, producer.current, shutter, 0#usize, free_surface.observation.Accumulation.ZERO⟩ := rfl

theorem into_producer_exact (history : History) :
    free_surface.observation.History.into_producer history = ok history.producer := rfl

theorem full_refusal (history : History) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (full : history.shutter.length ≤ history.completed) :
    free_surface.observation.History.advance history bytes budget =
      ok (.Err (.OutsideContract .WorkLimit), history, budget) := by
  simp only [free_surface.observation.History.advance, if_pos full]

theorem producer_refusal (history : History) (bytes : Slice Std.U8)
    (budget remaining : free_surface.UpdateBudget) (error : free_surface.Error)
    (back : Boundary.PreparedReply → free_surface.Producer)
    (room : ¬history.completed ≥ history.shutter.length)
    (prepared : free_surface.commit.Producer.prepare history.producer bytes budget =
      ok (.Err error, back, remaining)) :
    free_surface.observation.History.advance history bytes budget =
      ok (.Err (.Producer error), history, remaining) := by
  have returned := (Boundary.prepare_returned history.producer bytes budget remaining
    (.Err error) back prepared).1
  have restored := returned (.Err error)
  simp only [free_surface.observation.History.advance, if_neg room, prepared, bind_tc_ok]
  exact congrArg (fun producer => ok
    ((core.result.Result.Err (free_surface.observation.AdvanceError.Producer error) :
      core.result.Result free_surface.CellReceipt free_surface.observation.AdvanceError),
      { history with producer }, remaining)) restored

theorem accounting_refusal (history : History) (bytes : Slice Std.U8)
    (budget remaining : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : Boundary.PreparedReply → free_surface.Producer)
    (cell : free_surface.observation.CellMass) (error : free_surface.observation.OutsideContract)
    (room : ¬history.completed ≥ history.shutter.length)
    (prepare : free_surface.commit.Producer.prepare history.producer bytes budget =
      ok (.Ok prepared, back, remaining))
    (read : Array.index_usize history.shutter.cells history.completed = ok cell)
    (record : free_surface.observation.Accumulation.record history.accumulation
      prepared.reconstruction prepared.charge cell.covered (history.completed = 0#usize) =
        ok (.Err error)) :
    free_surface.observation.History.advance history bytes budget =
      ok (.Err (.OutsideContract error), history, remaining) := by
  obtain ⟨owner, returned, _⟩ := (Boundary.prepare_returned history.producer bytes budget remaining
    (.Ok prepared) back prepare).1
  have restored : back (.Ok prepared) = history.producer := (returned prepared).trans owner
  simp only [free_surface.observation.History.advance, if_neg room, prepare, bind_tc_ok]
  change (do
    let mass ← Array.index_usize history.shutter.cells history.completed
    let reply ← free_surface.observation.Accumulation.record history.accumulation
      prepared.reconstruction prepared.charge mass.covered (history.completed = 0#usize)
    match reply with
    | .Ok next => do
      let (receipt, changed) ← free_surface.commit.PreparedCell.commit prepared
      let ordinal ← history.completed + 1#usize
      ok ((core.result.Result.Ok receipt : core.result.Result free_surface.CellReceipt free_surface.observation.AdvanceError), { history with producer := back (.Ok { prepared with state := changed.state }), completed := ordinal, accumulation := next }, remaining)
    | .Err failure => ok ((core.result.Result.Err (free_surface.observation.AdvanceError.OutsideContract failure) : core.result.Result free_surface.CellReceipt free_surface.observation.AdvanceError),
        { history with producer := back (.Ok prepared) }, remaining)) =
      ok ((core.result.Result.Err (free_surface.observation.AdvanceError.OutsideContract error) : core.result.Result free_surface.CellReceipt free_surface.observation.AdvanceError), history, remaining)
  simp only [read, record, bind_tc_ok]
  exact congrArg (fun producer => ok
    ((core.result.Result.Err (free_surface.observation.AdvanceError.OutsideContract error) :
      core.result.Result free_surface.CellReceipt free_surface.observation.AdvanceError),
      { history with producer }, remaining)) restored

/-- A successful emitted wrapper step is the identical production advance,
with unchanged source origin/shutter and one nonwrapping observation ordinal. -/
theorem advance_success (history after : History) (bytes : Slice Std.U8)
    (budget remaining : free_surface.UpdateBudget) (receipt : free_surface.CellReceipt)
    (actual : free_surface.observation.History.advance history bytes budget =
      ok (.Ok receipt, after, remaining)) :
    free_surface.commit.Producer.advance history.producer bytes budget =
      ok (.Ok receipt, after.producer, remaining) ∧
      after.start = history.start ∧ after.shutter = history.shutter ∧
      after.completed.val = history.completed.val + 1 ∧
      ∃ prepared : free_surface.PreparedCell, ∃ cell : free_surface.observation.CellMass,
        Array.index_usize history.shutter.cells history.completed = ok cell ∧
        free_surface.observation.Accumulation.record history.accumulation
          prepared.reconstruction prepared.charge cell.covered (history.completed = 0#usize) =
            ok (.Ok after.accumulation) ∧ receipt.reconstruction = prepared.reconstruction ∧
          receipt.charge = prepared.charge := by
  by_cases full : history.completed ≥ history.shutter.length
  · simp only [free_surface.observation.History.advance, if_pos full] at actual
    cases actual
  · simp only [free_surface.observation.History.advance, if_neg full] at actual
    obtain ⟨⟨reply, back, debit⟩, prepare, rest⟩ := bind_returned _ _ _ actual
    cases reply with
    | Err error => cases rest
    | Ok prepared =>
      obtain ⟨cell, read, rest⟩ := bind_returned _ _ _ rest
      obtain ⟨reply, record, rest⟩ := bind_returned _ _ _ rest
      cases reply with
      | Err error => cases rest
      | Ok next =>
        obtain ⟨⟨returned, committed⟩, commit, rest⟩ := bind_returned _ _ _ rest
        obtain ⟨ordinal, increment, rest⟩ := bind_returned _ _ _ rest
        cases rest
        have value : ordinal.val = history.completed.val + 1 := by
          have spec := Std.Usize.add_spec (x := history.completed) (y := 1#usize)
          have bounded : history.completed.val + (1#usize).val ≤ Std.Usize.max := by
            have positive : history.completed.val < history.shutter.length.val := by scalar_tac
            have limit := history.shutter.length.bv.isLt
            change history.completed.val + 1 ≤ Std.Usize.max
            scalar_tac
          obtain ⟨expected, called, eq⟩ := spec_imp_exists (spec bounded)
          rw [increment] at called
          cases called
          simpa only [show (1#usize).val = 1 from rfl] using eq
        have producerCall : free_surface.commit.Producer.advance history.producer bytes budget =
            ok (.Ok receipt, back (.Ok { prepared with state := committed.state }), remaining) := by
          simp only [NavierFreeSurfaceSource.free_surface.commit.Producer.advance, prepare, bind_tc_ok]
          exact congrArg (fun call : Result (free_surface.CellReceipt × free_surface.PreparedCell) => do
            let (r, pc) ← call
            ok ((core.result.Result.Ok r : core.result.Result free_surface.CellReceipt free_surface.Error), back (.Ok { prepared with state := pc.state }), remaining)) commit
        have installed : receipt.reconstruction = prepared.reconstruction ∧
            receipt.charge = prepared.charge := by
          change NavierFreeSurfaceSource.free_surface.commit.PreparedCell.commit prepared =
            ok (receipt, committed) at commit
          unfold NavierFreeSurfaceSource.free_surface.commit.PreparedCell.commit at commit
          obtain ⟨_, _, rest⟩ := bind_returned _ _ _ commit
          split at rest
          · cases rest
            exact ⟨rfl, rfl⟩
          · obtain ⟨_, _, rest⟩ := bind_returned _ _ _ rest
            cases rest
            exact ⟨rfl, rfl⟩
        exact ⟨producerCall, rfl, rfl, value, prepared, cell, read, record, installed⟩

/-- Recorded executions use actual wrapper calls; source admission meanings stay
explicit, as in the existing production execution relation. -/
inductive Executed : History → free_surface.UpdateBudget → List (Slice Std.U8) →
    List free_surface.CellReceipt → History → free_surface.UpdateBudget → Prop
  | nil (history : History) (budget : free_surface.UpdateBudget) :
      Executed history budget [] [] history budget
  | cons {history after final : History} {budget debit remaining : free_surface.UpdateBudget}
      {bytes : Slice Std.U8} {packets : List (Slice Std.U8)} {receipt : free_surface.CellReceipt}
      {receipts : List free_surface.CellReceipt}
      (actual : free_surface.observation.History.advance history bytes budget =
        ok (.Ok receipt, after, debit))
      (meaning : Success.ReceiptMeaning history.producer bytes receipt)
      (tail : Executed after debit packets receipts final remaining) :
      Executed history budget (bytes :: packets) (receipt :: receipts) final remaining

theorem executed_source {history final : History} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    (execution : Executed history budget packets receipts final remaining) :
    Success.Executed history.producer budget packets receipts final.producer remaining := by
  induction execution with
  | nil history budget => exact .nil history.producer budget
  | cons actual meaning _ ih => exact .cons (advance_success _ _ _ _ _ _ actual).1 meaning ih

theorem accuracy_pass (history : History) (request : Request)
    (data : free_surface.observation.AccuracyData)
    (computed : free_surface.observation.History.accuracy_data history request = ok (.Ok data))
    (within : data.total_q32 < request.tolerance_q32) :
    free_surface.observation.History.accuracy history request =
      ok (.Pass ⟨history, request, data⟩) := by
  simp only [free_surface.observation.History.accuracy, computed, bind_tc_ok, if_pos within]

theorem accuracy_inconclusive (history : History) (request : Request)
    (data : free_surface.observation.AccuracyData)
    (computed : free_surface.observation.History.accuracy_data history request = ok (.Ok data))
    (unresolved : ¬data.total_q32 < request.tolerance_q32) :
    free_surface.observation.History.accuracy history request =
      ok (.Inconclusive ⟨history, request, data⟩) := by
  simp only [free_surface.observation.History.accuracy, computed, bind_tc_ok, if_neg unresolved]

theorem accuracy_outside (history : History) (request : Request)
    (error : free_surface.observation.OutsideContract)
    (computed : free_surface.observation.History.accuracy_data history request = ok (.Err error)) :
    free_surface.observation.History.accuracy history request = ok (.OutsideContract error) := by
  simp only [free_surface.observation.History.accuracy, computed, bind_tc_ok]

end Navier.FreeSurface.Observation
