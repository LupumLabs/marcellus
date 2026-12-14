import Navier.FreeSurface.Boundary
import Navier.FreeSurface.Admission

/-! Work spending and custody at the emitted transaction boundary. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface.Boundary

namespace Navier.FreeSurface.BoundaryRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def emptyPacket : Slice Std.U8 := ⟨[], by decide⟩

private theorem charge_one :
    free_surface.UpdateBudget.charge ⟨1#u32⟩ = ok (.Ok (), ⟨0#u32⟩) := by
  obtain ⟨after, called, spent⟩ := charge_positive ⟨1#u32⟩ (by decide)
  have zero : after.remaining = 0#u32 := by scalar_tac
  have same : after = ⟨0#u32⟩ := by cases after; simp_all
  simpa only [same] using called

private theorem charge_two :
    free_surface.UpdateBudget.charge ⟨2#u32⟩ = ok (.Ok (), ⟨1#u32⟩) := by
  obtain ⟨after, called, spent⟩ := charge_positive ⟨2#u32⟩ (by decide)
  have one : after.remaining = 1#u32 := by scalar_tac
  have same : after = ⟨1#u32⟩ := by cases after; simp_all
  simpa only [same] using called

private theorem empty_refuses (owner : free_surface.Producer) :
    free_surface.packet.admit emptyPacket owner.sequence owner.current.force = ok (.Err .PacketSize) := by
  apply Admission.admit_refuses
  exact Or.inl ⟨by decide, rfl⟩

theorem no_work_skips_malformed_packet (owner : free_surface.Producer) :
    free_surface.commit.Producer.prepare owner emptyPacket ⟨0#u32⟩ =
      ok (.Err .Work, (fun _ => owner), ⟨0#u32⟩) ∧
    free_surface.commit.Producer.advance owner emptyPacket ⟨0#u32⟩ =
      ok (.Err .Work, owner, ⟨0#u32⟩) := by
  refine ⟨prepare_no_work _ _, ?_⟩
  simp only [free_surface.commit.Producer.advance, prepare_no_work, bind_tc_ok]
  rfl

theorem malformed_packet_spends_one (owner : free_surface.Producer) :
    free_surface.commit.Producer.prepare owner emptyPacket ⟨1#u32⟩ =
      ok (.Err .PacketSize, (fun _ => owner), ⟨0#u32⟩) ∧
    free_surface.commit.Producer.advance owner emptyPacket ⟨1#u32⟩ =
      ok (.Err .PacketSize, owner, ⟨0#u32⟩) := by
  have prepared : free_surface.commit.Producer.prepare owner emptyPacket ⟨1#u32⟩ =
      ok (.Err .PacketSize, (fun _ => owner), ⟨0#u32⟩) := by
    simp only [free_surface.commit.Producer.prepare, charge_one, empty_refuses, bind_tc_ok]
    rfl
  exact ⟨prepared, refusal_restores _ _ _ _ _ _ prepared⟩

theorem repeated_refusal_cannot_refund (owner : free_surface.Producer) :
    free_surface.commit.Producer.advance owner emptyPacket ⟨2#u32⟩ =
      ok (.Err .PacketSize, owner, ⟨1#u32⟩) ∧
    free_surface.commit.Producer.advance owner emptyPacket ⟨1#u32⟩ =
      ok (.Err .PacketSize, owner, ⟨0#u32⟩) ∧
    free_surface.commit.Producer.advance owner emptyPacket ⟨0#u32⟩ =
      ok (.Err .Work, owner, ⟨0#u32⟩) := by
  refine ⟨?_, (malformed_packet_spends_one owner).2, (no_work_skips_malformed_packet owner).2⟩
  apply refusal_restores owner emptyPacket ⟨2#u32⟩ ⟨1#u32⟩ .PacketSize (fun _ => owner)
  simp only [free_surface.commit.Producer.prepare, charge_two, empty_refuses, bind_tc_ok]
  rfl

theorem cancellation_preserves_spent_credit (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (after : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : PreparedReply → free_surface.Producer)
    (actual : free_surface.commit.Producer.prepare owner bytes ⟨1#u32⟩ =
      ok (.Ok prepared, back, after)) :
    free_surface.commit.PreparedCell.cancel prepared = ok prepared ∧
      back (.Ok prepared) = owner ∧ after.remaining = 0#u32 := by
  obtain ⟨cancelled, restored⟩ := cancel_restores owner bytes ⟨1#u32⟩ after prepared back actual
  have spent := prepare_positive_spent owner bytes ⟨1#u32⟩ after (.Ok prepared) back (by decide) actual
  exact ⟨cancelled, restored, by scalar_tac⟩

theorem successful_callback_error_restores_owner (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (after : free_surface.UpdateBudget) (prepared : free_surface.PreparedCell)
    (back : PreparedReply → free_surface.Producer) (error : free_surface.Error)
    (actual : free_surface.commit.Producer.prepare owner bytes ⟨1#u32⟩ =
      ok (.Ok prepared, back, after)) :
    back (.Err error) = owner ∧ after.remaining = 0#u32 := by
  obtain ⟨⟨_, _, callback⟩, _⟩ := prepare_returned owner bytes ⟨1#u32⟩ after (.Ok prepared) back actual
  have spent := prepare_positive_spent owner bytes ⟨1#u32⟩ after (.Ok prepared) back (by decide) actual
  exact ⟨callback error, by scalar_tac⟩

theorem maximal_credit_debits_once :
    free_surface.UpdateBudget.charge ⟨4294967295#u32⟩ = ok (.Ok (), ⟨4294967294#u32⟩) := by
  obtain ⟨after, called, spent⟩ := charge_positive ⟨4294967295#u32⟩ (by decide)
  have value : after.remaining = 4294967294#u32 := by scalar_tac
  have same : after = ⟨4294967294#u32⟩ := by cases after; simp_all
  simpa only [same] using called

theorem commit_wraps_both_counters (prepared : free_surface.PreparedCell)
    (sequence : prepared.state.sequence = 65535#u16)
    (position : prepared.state.ledger.position = 512#usize) :
    ∃ receipt after, free_surface.commit.PreparedCell.commit prepared = ok (receipt, after) ∧
      receipt.reconstruction = prepared.reconstruction ∧ receipt.charge = prepared.charge ∧
      receipt.totals = prepared.totals ∧ after.state.parameters = prepared.state.parameters ∧
      after.state.origin = prepared.state.origin ∧ after.state.sequence = 0#u16 ∧
      after.state.ledger.position = 0#usize ∧
      after.state.ledger.ring = prepared.state.ledger.ring.set prepared.state.ledger.position prepared.charge ∧
      after.state.ledger.totals = prepared.totals := by
  obtain ⟨receipt, after, called, meaning⟩ := commit_total prepared (by rw [position]; decide)
  rcases meaning with ⟨reconstruction, charge, totals, _, _, _, parameters, origin, _, next, ring, stored, index, _⟩
  refine ⟨receipt, after, called, reconstruction, charge, totals, parameters, origin, ?_, ?_, ring, stored⟩
  · apply UScalar.eq_of_val_eq
    simpa [sequence] using next
  · apply UScalar.eq_of_val_eq
    simpa [position] using index

theorem commit_advances_from_zero (prepared : free_surface.PreparedCell)
    (sequence : prepared.state.sequence = 0#u16)
    (position : prepared.state.ledger.position = 0#usize) :
    ∃ receipt after, free_surface.commit.PreparedCell.commit prepared = ok (receipt, after) ∧
      after.state.sequence = 1#u16 ∧ after.state.ledger.position = 1#usize := by
  obtain ⟨receipt, after, called, meaning⟩ := commit_total prepared (by rw [position]; decide)
  rcases meaning with ⟨_, _, _, _, _, _, _, _, _, next, _, _, index, _⟩
  refine ⟨receipt, after, called, ?_, ?_⟩
  · apply UScalar.eq_of_val_eq
    simpa [sequence] using next
  · apply UScalar.eq_of_val_eq
    simpa [position] using index

end Navier.FreeSurface.BoundaryRegressions
