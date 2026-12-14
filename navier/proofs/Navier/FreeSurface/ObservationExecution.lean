import Navier.FreeSurface.ObservationHistory
import Navier.Semantics.FreeSurfaceSourcePrefix

/-! Actual attempts, including refusals, and the accepted source execution bridge.
The replay budget erases refused attempts only in the semantic witness; the
transcript retains their actual budgets and their unchanged owned prefixes. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationExecution

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

private theorem prepare_replay (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget remaining fresh : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : Boundary.PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget = ok (.Ok prepared, back, remaining))
    (available : 0 < fresh.remaining.val) :
    ∃ debit, free_surface.commit.Producer.prepare owner bytes fresh = ok (.Ok prepared, back, debit) ∧
      debit.remaining.val + 1 = fresh.remaining.val := by
  change NavierFreeSurfaceSource.free_surface.commit.Producer.prepare owner bytes budget = _ at actual
  unfold NavierFreeSurfaceSource.free_surface.commit.Producer.prepare at actual
  obtain ⟨⟨charged, oldDebit⟩, _, rest⟩ := bind_success _ _ actual
  cases charged with
  | Err error => cases rest
  | Ok chargedValue =>
    obtain ⟨parsed, parse, rest⟩ := bind_success _ _ rest
    cases parsed with
    | Err error => cases rest
    | Ok piece =>
      obtain ⟨candidate, candidateCall, rest⟩ := bind_success _ _ rest
      cases candidate with
      | Err error => cases rest
      | Ok reconstruction =>
        obtain ⟨charge, chargeCall, rest⟩ := bind_success _ _ rest
        obtain ⟨proposed, propose, rest⟩ := bind_success _ _ rest
        cases proposed with
        | Err error => cases rest
        | Ok totals =>
          cases rest
          obtain ⟨debit, charged, spent⟩ := Boundary.charge_positive fresh available
          refine ⟨debit, ?_, spent⟩
          simp! only [free_surface.commit.Producer.prepare,
            NavierFreeSurfaceSource.free_surface.commit.Producer.prepare, charged, parse,
            candidateCall, chargeCall, propose, bind_tc_ok]

theorem advance_replay (history after : Observation.History) (bytes : Slice Std.U8)
    (budget remaining fresh : free_surface.UpdateBudget) (receipt : free_surface.CellReceipt)
    (actual : free_surface.observation.History.advance history bytes budget = ok (.Ok receipt, after, remaining))
    (available : 0 < fresh.remaining.val) :
    ∃ debit, free_surface.observation.History.advance history bytes fresh = ok (.Ok receipt, after, debit) ∧
      debit.remaining.val + 1 = fresh.remaining.val := by
  by_cases full : history.completed ≥ history.shutter.length
  · rw [Observation.full_refusal history bytes budget full] at actual
    cases actual
  · simp only [free_surface.observation.History.advance, if_neg full] at actual
    obtain ⟨⟨reply, back, debit⟩, prepare, rest⟩ := bind_success _ _ actual
    cases reply with
    | Err error => cases rest
    | Ok prepared =>
      obtain ⟨cell, read, rest⟩ := bind_success _ _ rest
      obtain ⟨reply, record, rest⟩ := bind_success _ _ rest
      cases reply with
      | Err error => cases rest
      | Ok next =>
        obtain ⟨⟨returned, committed⟩, commit, rest⟩ := bind_success _ _ rest
        obtain ⟨ordinal, increment, rest⟩ := bind_success _ _ rest
        cases rest
        obtain ⟨newDebit, replay, spent⟩ := prepare_replay history.producer bytes budget remaining
          fresh prepared back prepare available
        refine ⟨newDebit, ?_, spent⟩
        simp! only [free_surface.observation.History.advance, if_neg full, replay, read, record,
          commit, increment, bind_tc_ok]

theorem advance_refusal (history after : Observation.History) (bytes : Slice Std.U8)
    (budget remaining : free_surface.UpdateBudget) (error : free_surface.observation.AdvanceError)
    (actual : free_surface.observation.History.advance history bytes budget = ok (.Err error, after, remaining)) :
    after = history := by
  by_cases full : history.completed ≥ history.shutter.length
  · rw [Observation.full_refusal history bytes budget full] at actual
    cases actual
    rfl
  · simp only [free_surface.observation.History.advance, if_neg full] at actual
    obtain ⟨⟨reply, back, debit⟩, prepare, rest⟩ := bind_success _ _ actual
    cases reply with
    | Err error =>
      cases rest
      have restored := (Boundary.prepare_returned history.producer bytes budget remaining (.Err error) back prepare).1
      have same := restored (.Err error)
      exact congrArg (fun producer => { history with producer }) same
    | Ok prepared =>
      obtain ⟨cell, _, rest⟩ := bind_success _ _ rest
      obtain ⟨reply, _, rest⟩ := bind_success _ _ rest
      cases reply with
      | Err error =>
        cases rest
        obtain ⟨same, returned, _⟩ := (Boundary.prepare_returned history.producer bytes budget remaining (.Ok prepared) back prepare).1
        exact congrArg (fun producer => { history with producer }) ((returned prepared).trans same)
      | Ok next =>
        obtain ⟨⟨returned, committed⟩, _, rest⟩ := bind_success _ _ rest
        obtain ⟨ordinal, _, rest⟩ := bind_success _ _ rest
        cases rest

inductive Transcript : Observation.History → free_surface.UpdateBudget →
    List (Slice Std.U8) → List (Slice Std.U8) → List free_surface.CellReceipt →
    Observation.History → free_surface.UpdateBudget → Prop
  | nil (history : Observation.History) (budget : free_surface.UpdateBudget) :
      Transcript history budget [] [] [] history budget
  | committed {history after final : Observation.History}
      {budget debit remaining : free_surface.UpdateBudget} {bytes : Slice Std.U8}
      {attempts packets : List (Slice Std.U8)} {receipt : free_surface.CellReceipt}
      {receipts : List free_surface.CellReceipt}
      (actual : free_surface.observation.History.advance history bytes budget = ok (.Ok receipt, after, debit))
      (tail : Transcript after debit attempts packets receipts final remaining) :
      Transcript history budget (bytes :: attempts) (bytes :: packets) (receipt :: receipts) final remaining
  | refused {history after final : Observation.History}
      {budget debit remaining : free_surface.UpdateBudget} {bytes : Slice Std.U8}
      {attempts packets : List (Slice Std.U8)} {error : free_surface.observation.AdvanceError}
      {receipts : List free_surface.CellReceipt}
      (actual : free_surface.observation.History.advance history bytes budget = ok (.Err error, after, debit))
      (tail : Transcript after debit attempts packets receipts final remaining) :
      Transcript history budget (bytes :: attempts) packets receipts final remaining

theorem transcript_shape {history final : Observation.History}
    {budget remaining : free_surface.UpdateBudget} {attempts packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (transcript : Transcript history budget attempts packets receipts final remaining) :
    final.start = history.start ∧ final.shutter = history.shutter ∧
      final.completed.val = history.completed.val + receipts.length ∧ packets.length = receipts.length := by
  induction transcript with
  | nil history budget => exact ⟨rfl, rfl, by simp, rfl⟩
  | committed actual _ ih =>
    obtain ⟨_, start, shutter, count, _⟩ := Observation.advance_success _ _ _ _ _ _ actual
    refine ⟨ih.1.trans start, ih.2.1.trans shutter, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa only [List.length_cons] using congrArg Nat.succ ih.2.2.2
  | refused actual _ ih =>
    have same := advance_refusal _ _ _ _ _ _ actual
    simpa only [same] using ih

/-- Source meanings are derived from actual calls and the existing accepted
source admission theorem. Refusals preserve the owned prefix and are erased
only from the proof witness's attempt budget, never from the actual transcript. -/
theorem transcript_execution {history final : Observation.History}
    {budget remaining : free_surface.UpdateBudget} {attempts packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (transcript : Transcript history budget attempts packets receipts final remaining)
    (invariant : Success.OwnerInvariant history.producer)
    (legal : Success.LegalPrefix history.producer.sequence history.producer.current.force
      (SuccessWindow.events history.producer.ledger) packets)
    (fresh : free_surface.UpdateBudget) (available : packets.length ≤ fresh.remaining.val) :
    ∃ debit, Observation.Executed history fresh packets receipts final debit ∧
      Success.OwnerInvariant final.producer := by
  induction transcript generalizing fresh with
  | nil history budget => exact ⟨fresh, .nil history fresh, invariant⟩
  | @committed history after final budget debit remaining bytes attempts packets receipt receipts actual tail ih =>
    obtain ⟨admitted, window, legalTail⟩ := legal
    have positive : 0 < fresh.remaining.val := by simp only [List.length_cons] at available; omega
    obtain ⟨newDebit, replay, spent⟩ := advance_replay _ _ _ _ _ fresh _ actual positive
    have source := (Observation.advance_success _ _ _ _ _ _ replay).1
    have nextWindow : (SuccessWindow.events history.producer.ledger).tail.sum + (Success.swap bytes).toNat ≤ 4 := by
      simpa only [Success.nextEvents, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] using window
    obtain ⟨expected, next, charged, called, nextInvariant, _, _, forceAfter, sequenceAfter,
      historyAfter, _, meaning⟩ := Success.step_total history.producer bytes fresh invariant admitted positive nextWindow
    have same := Result.ok.inj (source.symm.trans called)
    have receiptSame : receipt = expected := core.result.Result.Ok.inj (congrArg Prod.fst same)
    have ownerSame : after.producer = next := congrArg (fun x => x.2.1) same
    have debitSame : newDebit = charged := congrArg (fun x => x.2.2) same
    subst expected next charged
    have sequence : after.producer.sequence = Success.nextSequence history.producer.sequence := UScalar.eq_of_val_eq sequenceAfter
    have afterLegal : Success.LegalPrefix after.producer.sequence after.producer.current.force
        (SuccessWindow.events after.producer.ledger) packets := by
      rw [sequence, forceAfter, historyAfter]
      exact legalTail
    obtain ⟨finalDebit, execution, finalInvariant⟩ := ih nextInvariant afterLegal newDebit
      (by simp only [List.length_cons] at available; omega)
    exact ⟨finalDebit, .cons replay meaning execution, finalInvariant⟩
  | @refused history after final budget debit remaining bytes attempts packets error receipts actual tail ih =>
    have same := advance_refusal _ _ _ _ _ _ actual
    subst after
    exact ih invariant legal fresh available

theorem transcript_view (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (transcript : Transcript history budget attempts packets receipts final remaining)
    (complete : final.completed = final.shutter.length)
    (invariant : Success.OwnerInvariant producer)
    (legal : Success.LegalPrefix producer.sequence producer.current.force
      (SuccessWindow.events producer.ledger) packets) :
    ∃ debit, ∃ execution : Observation.Executed history ⟨513#u32⟩ packets receipts final debit,
      Nonempty (Navier.Semantics.FreeSurfaceSourcePrefix.ExecutionView (Observation.executed_source execution)) ∧
      final.start = producer.current ∧ final.shutter = shutter ∧
      receipts.length = shutter.length.val ∧ 0 < receipts.length := by
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  have same := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans historyCall)
  subst history
  obtain ⟨start, fixedShutter, count, lengths⟩ := transcript_shape transcript
  have length : receipts.length = shutter.length.val := by
    have completeVal := congrArg UScalar.val complete
    rw [fixedShutter] at completeVal
    simpa using count.symm.trans completeVal
  have available : packets.length ≤ (513#u32).val := by
    rw [lengths, length]
    exact admitted.length_bound
  obtain ⟨debit, execution, _⟩ := transcript_execution transcript invariant legal ⟨513#u32⟩ available
  have view := Navier.Semantics.FreeSurfaceSourcePrefix.execution_view (Observation.executed_source execution)
    invariant legal available
  exact ⟨debit, execution, view, start, fixedShutter, length, by rw [length]; exact admitted.positive_length⟩

end Navier.FreeSurface.ObservationExecution
