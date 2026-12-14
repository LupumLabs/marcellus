import Navier.FreeSurfaceSource.Funs
import Navier.FreeSurface.Ledger

/-! Custody, work and returned-state equations of the actual transaction API. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource

namespace Navier.FreeSurface.Boundary

set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev PreparedReply := core.result.Result free_surface.PreparedCell free_surface.Error

def Returned (owner : free_surface.Producer) (reply : PreparedReply)
    (back : PreparedReply → free_surface.Producer) : Prop :=
  match reply with
  | .Err _ => ∀ changed, back changed = owner
  | .Ok prepared => prepared.state = owner ∧
      (∀ changed, back (.Ok changed) = changed.state) ∧
      (∀ error, back (.Err error) = owner)

private theorem bind_returned {α β : Type} (first : Result α)
    (next : α → Result β) (value : β) (actual : (first >>= next) = ok value) :
    ∃ input, first = ok input ∧ next input = ok value := by
  cases first with
  | fail error => cases actual
  | div => cases actual
  | ok input => exact ⟨input, rfl, actual⟩

theorem charge_zero (budget : free_surface.UpdateBudget)
    (empty : budget.remaining = 0#u32) :
    free_surface.UpdateBudget.charge budget = ok (.Err .Work, budget) := by
  simp [free_surface.UpdateBudget.charge, empty]

theorem charge_positive (budget : free_surface.UpdateBudget)
    (available : 0 < budget.remaining.val) :
    ∃ after, free_surface.UpdateBudget.charge budget = ok (.Ok (), after) ∧
      after.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨remaining, subtracted, value⟩ := spec_imp_exists
    (Std.U32.sub_spec (x := budget.remaining) (y := 1#u32) (by scalar_tac))
  have nonzero : budget.remaining ≠ 0#u32 := by scalar_tac
  refine ⟨⟨remaining⟩, ?_, ?_⟩
  · simp [free_surface.UpdateBudget.charge, nonzero, subtracted, bind_tc_ok]
  · change remaining.val + 1 = budget.remaining.val
    simp only [show (1#u32).val = 1 from rfl] at value
    omega

theorem charge_total (budget : free_surface.UpdateBudget) :
    ∃ reply after, free_surface.UpdateBudget.charge budget = ok (reply, after) ∧
      ((reply = .Err .Work ∧ after = budget ∧ budget.remaining.val = 0) ∨
       (reply = .Ok () ∧ after.remaining.val + 1 = budget.remaining.val)) := by
  by_cases empty : budget.remaining = 0#u32
  · exact ⟨.Err .Work, budget, charge_zero budget empty, Or.inl ⟨rfl, rfl, by scalar_tac⟩⟩
  · obtain ⟨after, actual, debit⟩ := charge_positive budget (by scalar_tac)
    exact ⟨.Ok (), after, actual, Or.inr ⟨rfl, debit⟩⟩

theorem prepare_returned (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget after : free_surface.UpdateBudget) (reply : PreparedReply)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget =
      ok (reply, back, after)) :
    Returned owner reply back ∧
      ∃ charged, free_surface.UpdateBudget.charge budget = ok (charged, after) := by
  unfold free_surface.commit.Producer.prepare at actual
  obtain ⟨⟨charged, debited⟩, charge, actual⟩ := bind_returned _ _ _ actual
  cases charged with
  | Err error =>
    cases actual
    exact ⟨by simp [Returned], _, charge⟩
  | Ok chargedUnit =>
    obtain ⟨parsed, parsedCall, actual⟩ := bind_returned _ _ _ actual
    cases parsed with
    | Err error =>
      cases actual
      exact ⟨by simp [Returned], _, charge⟩
    | Ok piece =>
      obtain ⟨candidate, candidateCall, actual⟩ := bind_returned _ _ _ actual
      cases candidate with
      | Err error =>
        cases actual
        exact ⟨by simp [Returned], _, charge⟩
      | Ok reconstruction =>
        obtain ⟨cellCharge, cellChargeCall, actual⟩ := bind_returned _ _ _ actual
        obtain ⟨ledger, ledgerCall, actual⟩ := bind_returned _ _ _ actual
        cases ledger with
        | Err error =>
          cases actual
          exact ⟨by simp [Returned], _, charge⟩
        | Ok totals =>
          cases actual
          refine ⟨⟨rfl, ?_, ?_⟩, _, charge⟩
          · intro changed
            cases changed
            rfl
          · intro error
            rfl

theorem prepare_work (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget after : free_surface.UpdateBudget) (reply : PreparedReply)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget =
      ok (reply, back, after)) :
    (after = budget ∧ budget.remaining.val = 0) ∨
      after.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨_, charged, charge⟩ := prepare_returned owner bytes budget after reply back actual
  obtain ⟨expected, debited, called, cases⟩ := charge_total budget
  rw [charge] at called
  cases called
  rcases cases with ⟨_, retained, empty⟩ | ⟨_, debit⟩
  · exact Or.inl ⟨retained, empty⟩
  · exact Or.inr debit

theorem prepare_positive_spent (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget after : free_surface.UpdateBudget) (reply : PreparedReply)
    (back : PreparedReply → free_surface.Producer)
    (available : 0 < budget.remaining.val)
    (actual : free_surface.commit.Producer.prepare owner bytes budget = ok (reply, back, after)) :
    after.remaining.val + 1 = budget.remaining.val := by
  rcases prepare_work owner bytes budget after reply back actual with empty | spent
  · omega
  · exact spent

theorem prepare_no_work (owner : free_surface.Producer) (bytes : Slice Std.U8) :
    free_surface.commit.Producer.prepare owner bytes ⟨0#u32⟩ =
      ok (.Err .Work, (fun _ => owner), ⟨0#u32⟩) := by
  simp [free_surface.commit.Producer.prepare, charge_zero, bind_tc_ok]

theorem prepare_of_calls (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget : free_surface.UpdateBudget) (piece : free_surface.packet.Piece)
    (reconstruction : free_surface.CellReconstruction) (charge : free_surface.CellCharge)
    (totals : free_surface.LedgerTotals) (available : 0 < budget.remaining.val)
    (parsed : free_surface.packet.admit bytes owner.sequence owner.current.force = ok (.Ok piece))
    (candidate : free_surface.evolution.Producer.candidate owner piece = ok (.Ok reconstruction))
    (charged : free_surface.profile.Chart.charge reconstruction.chart piece.swap = ok charge)
    (prospective : free_surface.ledger.Ledger.prospective owner.ledger charge = ok (.Ok totals)) :
    ∃ after back, free_surface.commit.Producer.prepare owner bytes budget =
      ok (.Ok ⟨owner, reconstruction, charge, totals⟩, back, after) ∧
      after.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨after, debited, spent⟩ := charge_positive budget available
  refine ⟨after, (fun returned => match returned with
    | .Ok (free_surface.PreparedCell.mk state _ _ _) => state
    | _ => owner), ?_, spent⟩
  simp only [free_surface.commit.Producer.prepare, debited, parsed, candidate, charged,
    prospective, bind_tc_ok]
  rfl

theorem cancel_exact (prepared : free_surface.PreparedCell) :
    free_surface.commit.PreparedCell.cancel prepared = ok prepared := rfl

theorem cancel_restores (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget after : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget =
      ok (.Ok prepared, back, after)) :
    free_surface.commit.PreparedCell.cancel prepared = ok prepared ∧
      back (.Ok prepared) = owner := by
  obtain ⟨⟨state, callback, _⟩, _⟩ := prepare_returned owner bytes budget after (.Ok prepared) back actual
  exact ⟨rfl, (callback prepared).trans state⟩

theorem refusal_restores (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget after : free_surface.UpdateBudget) (error : free_surface.Error)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget =
      ok (.Err error, back, after)) :
    free_surface.commit.Producer.advance owner bytes budget =
      ok (.Err error, owner, after) := by
  have restored := (prepare_returned owner bytes budget after (.Err error) back actual).1
  simp only [free_surface.commit.Producer.advance, actual, bind_tc_ok]
  change ok (core.result.Result.Err error, back (.Err error), after) =
    ok (core.result.Result.Err error, owner, after)
  rw [restored (.Err error)]

theorem sequence_total (sequence : Std.U16) :
    ∃ next, (if sequence = core.num.U16.MAX then ok 0#u16 else sequence + 1#u16) =
      ok next ∧ next.val = (sequence.val + 1) % 65536 := by
  have last : core.num.U16.MAX = 65535#u16 := rfl
  by_cases final : sequence = core.num.U16.MAX
  · refine ⟨0#u16, by simp only [if_pos final], ?_⟩
    have value : sequence.val = 65535 := by rw [last] at final; scalar_tac
    simp [value]
  · obtain ⟨next, incremented, value⟩ := spec_imp_exists
      (Std.U16.add_spec (x := sequence) (y := 1#u16) (by rw [last] at final; scalar_tac))
    refine ⟨next, by simpa only [if_neg final] using incremented, ?_⟩
    have nextValue : next.val = sequence.val + 1 := by
      simpa only [show (1#u16).val = 1 from rfl] using value
    have bound : sequence.val + 1 < 65536 := by rw [last] at final; scalar_tac
    rw [nextValue, Nat.mod_eq_of_lt bound]

def Committed (prepared : free_surface.PreparedCell) (receipt : free_surface.CellReceipt)
    (after : free_surface.PreparedCell) : Prop :=
  receipt.reconstruction = prepared.reconstruction ∧ receipt.charge = prepared.charge ∧
  receipt.totals = prepared.totals ∧
  after.reconstruction = prepared.reconstruction ∧ after.charge = prepared.charge ∧
  after.totals = prepared.totals ∧ after.state.parameters = prepared.state.parameters ∧
  after.state.origin = prepared.state.origin ∧
  after.state.current = ⟨prepared.reconstruction.chart, prepared.reconstruction.eta_end,
    prepared.reconstruction.force_end⟩ ∧
  after.state.sequence.val = (prepared.state.sequence.val + 1) % 65536 ∧
  after.state.ledger.ring = prepared.state.ledger.ring.set prepared.state.ledger.position prepared.charge ∧
  after.state.ledger.totals = prepared.totals ∧
  after.state.ledger.position.val = (prepared.state.ledger.position.val + 1) % 513 ∧
  after.state.ledger.position.val < 513

theorem commit_total (prepared : free_surface.PreparedCell)
    (position : prepared.state.ledger.position.val < 513) :
    ∃ receipt after, free_surface.commit.PreparedCell.commit prepared = ok (receipt, after) ∧
      Committed prepared receipt after := by
  obtain ⟨ledger, installed, ring, totals, nextPosition, positionBound⟩ :=
    Ledger.install_total prepared.state.ledger prepared.charge prepared.totals position
  obtain ⟨next, advanced, sequence⟩ := sequence_total prepared.state.sequence
  let receipt : free_surface.CellReceipt := ⟨prepared.reconstruction, prepared.charge, prepared.totals⟩
  let state : free_surface.Producer := { prepared.state with
    current := ⟨prepared.reconstruction.chart, prepared.reconstruction.eta_end,
      prepared.reconstruction.force_end⟩, ledger, sequence := next }
  let after : free_surface.PreparedCell := { prepared with state }
  refine ⟨receipt, after, ?_, ?_⟩
  · by_cases final : prepared.state.sequence = core.num.U16.MAX
    · simp only [if_pos final] at advanced
      cases advanced
      simp only [free_surface.commit.PreparedCell.commit, installed, bind_tc_ok, if_pos final]
      rfl
    · simp only [if_neg final] at advanced
      simp only [free_surface.commit.PreparedCell.commit, installed, bind_tc_ok, if_neg final,
        advanced]
      rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sequence, ring, totals,
      nextPosition, positionBound⟩

theorem advance_prepared (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (budget afterBudget : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes budget =
      ok (.Ok prepared, back, afterBudget)) (position : owner.ledger.position.val < 513) :
    ∃ receipt committed, free_surface.commit.Producer.advance owner bytes budget =
      ok (.Ok receipt, committed.state, afterBudget) ∧ Committed prepared receipt committed ∧
      afterBudget.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨⟨ownerState, callback, _⟩, _⟩ :=
    prepare_returned owner bytes budget afterBudget (.Ok prepared) back actual
  obtain ⟨receipt, committed, commit, installed⟩ := commit_total prepared (by simpa [ownerState] using position)
  refine ⟨receipt, committed, ?_, installed, ?_⟩
  · simp only [free_surface.commit.Producer.advance, actual, bind_tc_ok]
    change (do
      let (returned, updated) ← free_surface.commit.PreparedCell.commit prepared
      ok (core.result.Result.Ok returned,
        back (.Ok {prepared with state := updated.state}), afterBudget)) = _
    rw [commit]
    simp only [bind_tc_ok]
    rw [callback]
  · obtain ⟨charged, charge⟩ :=
      (prepare_returned owner bytes budget afterBudget (.Ok prepared) back actual).2
    obtain ⟨expected, debited, called, alternatives⟩ := charge_total budget
    rw [charge] at called
    cases called
    rcases alternatives with ⟨emptyReply, _, empty⟩ | ⟨_, debit⟩
    · have zero : budget.remaining = 0#u32 := by scalar_tac
      simp only [free_surface.commit.Producer.prepare, charge_zero budget zero, bind_tc_ok] at actual
      cases actual
    · exact debit

end Navier.FreeSurface.Boundary
