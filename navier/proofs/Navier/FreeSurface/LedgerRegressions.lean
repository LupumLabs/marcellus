import Navier.FreeSurface.Ledger
import Mathlib.Tactic.NormNum

/-! Exact ring replacement and the four-event admission boundary. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource
open Navier.FreeSurface.Ledger

namespace Navier.FreeSurface.LedgerRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

def eventCharge : free_surface.CellCharge := ⟨11#u128, 13#u128, 17#u64, 19#u64, 1#u8⟩
def incomingCharge : free_surface.CellCharge := ⟨23#u128, 29#u128, 31#u64, 37#u64, 1#u8⟩

def threeRing : Array free_surface.CellCharge 513#usize :=
  ⟨[eventCharge, eventCharge, eventCharge] ++ List.replicate 510 free_surface.ledger.ZERO_CHARGE,
    by simp⟩

def fourRing : Array free_surface.CellCharge 513#usize :=
  ⟨[eventCharge, eventCharge, eventCharge, eventCharge] ++ List.replicate 509 free_surface.ledger.ZERO_CHARGE,
    by simp⟩

def threeLedger : free_surface.ledger.Ledger :=
  ⟨threeRing, 3#usize, ⟨33#u128, 39#u128, 51#u128, 57#u128, 3#u8⟩⟩

def fourLedger (position : Std.Usize) : free_surface.ledger.Ledger :=
  ⟨fourRing, position, ⟨44#u128, 52#u128, 68#u128, 76#u128, 4#u8⟩⟩

private theorem replace_zero_head (value : ℕ) :
    ((List.replicate 510 0).set 0 value).sum = value := by
  rw [show List.replicate 510 0 = 0 :: List.replicate 509 0 from List.replicate_succ]
  simp

private theorem event_bound : ChargeBound eventCharge := by norm_num [ChargeBound, eventCharge]
private theorem incoming_bound : ChargeBound incomingCharge := by norm_num [ChargeBound, incomingCharge]

private theorem three_bounded : Bounded threeLedger := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro field
    cases field <;> norm_num [threeLedger, threeRing, totalValue, sum, chargeValue,
      eventCharge, free_surface.ledger.ZERO_CHARGE]
  · intro charge member
    have cases : charge = eventCharge ∨ charge = free_surface.ledger.ZERO_CHARGE := by
      simpa [threeLedger, threeRing, List.mem_replicate] using member
    rcases cases with rfl | rfl
    · exact event_bound
    · norm_num [ChargeBound, free_surface.ledger.ZERO_CHARGE]
  · norm_num [threeLedger, threeRing, sum, chargeValue, eventCharge, free_surface.ledger.ZERO_CHARGE]

private theorem four_bounded (position : Std.Usize) (inside : position.val < 513) :
    Bounded (fourLedger position) := by
  refine ⟨inside, ?_, ?_, ?_⟩
  · intro field
    cases field <;> norm_num [fourLedger, fourRing, totalValue, sum, chargeValue,
      eventCharge, free_surface.ledger.ZERO_CHARGE]
  · intro charge member
    have cases : charge = eventCharge ∨ charge = free_surface.ledger.ZERO_CHARGE := by
      simpa [fourLedger, fourRing, List.mem_replicate] using member
    rcases cases with rfl | rfl
    · exact event_bound
    · norm_num [ChargeBound, free_surface.ledger.ZERO_CHARGE]
  · norm_num [fourLedger, fourRing, sum, chargeValue, eventCharge, free_surface.ledger.ZERO_CHARGE]

private theorem totals_eq (left right : free_surface.LedgerTotals)
    (fields : ∀ field, totalValue field left = totalValue field right) : left = right := by
  have forcing := UScalar.eq_of_val_eq (fields .forcing)
  have residual := UScalar.eq_of_val_eq (fields .residual)
  have kinematic := UScalar.eq_of_val_eq (fields .kinematic)
  have jump := UScalar.eq_of_val_eq (fields .jump)
  have events := UScalar.eq_of_val_eq (fields .events)
  cases left
  cases right
  simp_all [totalValue]

private theorem read_array {α : Type} {N : Std.Usize} (values : Array α N) (index : Std.Usize)
    (inside : index.val < N.val) :
    Array.index_usize values index = ok (values.val[index.val]'(by simpa using inside)) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists (Array.index_usize_spec values index (by simpa using inside))
  simpa only [same] using called

theorem fourth_event_exact_totals :
    free_surface.ledger.Ledger.prospective threeLedger eventCharge =
      ok (.Ok ⟨44#u128, 52#u128, 68#u128, 76#u128, 4#u8⟩) := by
  obtain ⟨totals, called, fields⟩ := prospective_total threeLedger eventCharge three_bounded event_bound (by
    norm_num [nextRing, threeLedger, threeRing, Array.set_val_eq, sum, replace_zero_head, chargeValue,
      eventCharge, free_surface.ledger.ZERO_CHARGE])
  have same : totals = ⟨44#u128, 52#u128, 68#u128, 76#u128, 4#u8⟩ := by
    apply totals_eq
    intro field
    rw [fields]
    cases field <;> norm_num [nextRing, threeLedger, threeRing, Array.set_val_eq, sum, replace_zero_head, chargeValue,
      totalValue, eventCharge, free_surface.ledger.ZERO_CHARGE]
  simpa only [same] using called

theorem fourth_event_install_consistent :
    ∃ after, free_surface.ledger.Ledger.install threeLedger eventCharge
        ⟨44#u128, 52#u128, 68#u128, 76#u128, 4#u8⟩ = ok after ∧
      after.ring = threeRing.set 3#usize eventCharge ∧
      after.position = 4#usize ∧ after.totals.events = 4#u8 ∧ Bounded after := by
  obtain ⟨totals, after, prospective, installed, bounded⟩ :=
    prospective_install threeLedger eventCharge three_bounded event_bound (by
      norm_num [nextRing, threeLedger, threeRing, Array.set_val_eq, sum, replace_zero_head, chargeValue,
        eventCharge, free_surface.ledger.ZERO_CHARGE])
  rw [fourth_event_exact_totals] at prospective
  cases prospective
  obtain ⟨expected, called, ring, stored, position, _⟩ :=
    install_total threeLedger eventCharge ⟨44#u128, 52#u128, 68#u128, 76#u128, 4#u8⟩ (by decide)
  rw [installed] at called
  cases called
  refine ⟨after, installed, ring, ?_, ?_, bounded⟩
  · apply UScalar.eq_of_val_eq
    exact position
  · rw [stored]

theorem fifth_event_refuses :
    free_surface.ledger.Ledger.prospective (fourLedger 4#usize) eventCharge = ok (.Err .EventLimit) := by
  have indexed : Array.index_usize (fourLedger 4#usize).ring (fourLedger 4#usize).position =
      ok free_surface.ledger.ZERO_CHARGE := by
    simpa [fourLedger, fourRing] using read_array fourRing 4#usize (by decide)
  simp only [free_surface.ledger.Ledger.prospective, indexed, bind_tc_ok, lift]
  simp only [fourLedger, eventCharge, free_surface.ledger.ZERO_CHARGE]
  rfl

theorem eviction_permits_four_events :
    free_surface.ledger.Ledger.prospective (fourLedger 0#usize) incomingCharge =
      ok (.Ok ⟨56#u128, 68#u128, 82#u128, 94#u128, 4#u8⟩) := by
  obtain ⟨totals, called, fields⟩ := prospective_total (fourLedger 0#usize) incomingCharge
    (four_bounded _ (by decide)) incoming_bound (by
      norm_num [nextRing, fourLedger, fourRing, Array.set_val_eq, sum, replace_zero_head, chargeValue,
        incomingCharge, eventCharge, free_surface.ledger.ZERO_CHARGE])
  have same : totals = ⟨56#u128, 68#u128, 82#u128, 94#u128, 4#u8⟩ := by
    apply totals_eq
    intro field
    rw [fields]
    cases field <;> norm_num [nextRing, fourLedger, fourRing, Array.set_val_eq, sum, replace_zero_head, chargeValue,
      totalValue, incomingCharge, eventCharge, free_surface.ledger.ZERO_CHARGE]
  simpa only [same] using called

theorem eviction_install_exact_ring :
    ∃ after, free_surface.ledger.Ledger.install (fourLedger 0#usize) incomingCharge
        ⟨56#u128, 68#u128, 82#u128, 94#u128, 4#u8⟩ = ok after ∧
      after.ring = fourRing.set 0#usize incomingCharge ∧ after.position = 1#usize ∧
      after.totals = ⟨56#u128, 68#u128, 82#u128, 94#u128, 4#u8⟩ ∧ Bounded after := by
  obtain ⟨totals, after, prospective, installed, bounded⟩ := prospective_install (fourLedger 0#usize)
    incomingCharge (four_bounded _ (by decide)) incoming_bound (by
      norm_num [nextRing, fourLedger, fourRing, Array.set_val_eq, sum, chargeValue,
        incomingCharge, eventCharge, free_surface.ledger.ZERO_CHARGE])
  rw [eviction_permits_four_events] at prospective
  cases prospective
  obtain ⟨expected, called, ring, stored, position, _⟩ := install_total (fourLedger 0#usize)
    incomingCharge ⟨56#u128, 68#u128, 82#u128, 94#u128, 4#u8⟩ (by decide)
  rw [installed] at called
  cases called
  exact ⟨after, installed, ring, UScalar.eq_of_val_eq position, stored, bounded⟩

theorem last_slot_zero_install_wraps :
    ∃ after, free_surface.ledger.Ledger.install (fourLedger 512#usize) free_surface.ledger.ZERO_CHARGE
        (fourLedger 512#usize).totals = ok after ∧
      after.ring = fourRing ∧ after.position = 0#usize ∧ after.totals = (fourLedger 512#usize).totals := by
  obtain ⟨after, called, ring, totals, position, _⟩ := install_total (fourLedger 512#usize)
    free_surface.ledger.ZERO_CHARGE (fourLedger 512#usize).totals (by decide)
  refine ⟨after, called, ?_, ?_, totals⟩
  · rw [ring]
    apply Subtype.ext
    simp [fourLedger, fourRing, Array.set_val_eq]
  · apply UScalar.eq_of_val_eq
    simpa [fourLedger] using position

theorem new_ledger_has_513_zero_slots :
    ∃ ledger, free_surface.ledger.Ledger.new = ok ledger ∧ ledger.position = 0#usize ∧
      ledger.ring = Array.repeat 513#usize free_surface.ledger.ZERO_CHARGE ∧
      ledger.ring.val.length = 513 ∧ ledger.totals = free_surface.ledger.ZERO_TOTALS ∧ Bounded ledger := by
  obtain ⟨ledger, called, bounded⟩ := new_bounded
  have expected : free_surface.ledger.Ledger.new = ok
      (⟨Array.repeat 513#usize free_surface.ledger.ZERO_CHARGE, 0#usize,
        free_surface.ledger.ZERO_TOTALS⟩ : free_surface.ledger.Ledger) := rfl
  rw [called] at expected
  cases expected
  refine ⟨_, rfl, rfl, rfl, ?_, rfl, bounded⟩
  simp [Array.repeat_val]

theorem replace_underflow_refuses :
    free_surface.ledger.replace 0#u128 1#u128 0#u128 = ok (.Err .Arithmetic) := by
  obtain ⟨reply, called, meaning⟩ := replace_exact 0#u128 1#u128 0#u128
  cases reply with
  | Ok returned => norm_num [Replacement] at meaning
  | Err error => simpa only [meaning.1] using called

theorem replace_overflow_refuses :
    free_surface.ledger.replace 340282366920938463463374607431768211455#u128 0#u128 1#u128 =
      ok (.Err .Arithmetic) := by
  obtain ⟨reply, called, meaning⟩ := replace_exact
    340282366920938463463374607431768211455#u128 0#u128 1#u128
  cases reply with
  | Ok returned =>
    have equation := meaning.2
    have limit := returned.bv.isLt
    norm_num at equation limit
    omega
  | Err error => simpa only [meaning.1] using called

theorem full_width_replacement_subtracts_first :
    free_surface.ledger.replace 340282366920938463463374607431768211455#u128
      340282366920938463463374607431768211455#u128 340282366920938463463374607431768211455#u128 =
      ok (.Ok 340282366920938463463374607431768211455#u128) := by
  obtain ⟨returned, called, equation⟩ := replace_total
    340282366920938463463374607431768211455#u128
    340282366920938463463374607431768211455#u128
    340282366920938463463374607431768211455#u128 (by decide) (by norm_num)
  have same : returned = 340282366920938463463374607431768211455#u128 := by scalar_tac
  simpa only [same] using called

theorem inconsistent_event_total_refuses_normally :
    free_surface.ledger.Ledger.prospective
      {fourLedger 0#usize with totals := free_surface.ledger.ZERO_TOTALS} eventCharge = ok (.Err .Arithmetic) := by
  have indexed : Array.index_usize fourRing 0#usize = ok eventCharge := by
    simpa [fourRing] using read_array fourRing 0#usize (by decide)
  simp only [free_surface.ledger.Ledger.prospective, fourLedger]
  rw [indexed, bind_tc_ok]
  simp only [lift, free_surface.ledger.ZERO_TOTALS, eventCharge]
  rfl

end Navier.FreeSurface.LedgerRegressions
