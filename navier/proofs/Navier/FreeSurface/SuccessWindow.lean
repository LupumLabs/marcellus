import Navier.FreeSurface.Ledger

/-! Chronological interpretation of the fixed 513-cell source ring. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource

namespace Navier.FreeSurface.SuccessWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def chronological (ledger : free_surface.ledger.Ledger) : List free_surface.CellCharge :=
  ledger.ring.val.drop ledger.position.val ++ ledger.ring.val.take ledger.position.val

def events (ledger : free_surface.ledger.Ledger) : List ℕ :=
  (chronological ledger).map (Ledger.chargeValue .events)

theorem events_length (ledger : free_surface.ledger.Ledger) : (events ledger).length = 513 := by
  simp [events, chronological, ledger.ring.property]
  omega

theorem chronological_sum (ledger : free_surface.ledger.Ledger) (field : Ledger.Field) :
    Ledger.sum field (chronological ledger) = Ledger.sum field ledger.ring.val := by
  unfold Ledger.sum chronological
  rw [List.map_append, List.sum_append, Nat.add_comm]
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem take_set_successor {α : Type} (values : List α) (index : ℕ) (value : α)
    (inside : index < values.length) :
    (values.set index value).take (index + 1) = values.take index ++ [value] := by
  rw [List.take_succ_eq_append_getElem (by simpa using inside), List.getElem_set_self]
  rw [List.take_set]
  have beyond : (values.take index).length ≤ index := List.length_take_le _ _
  rw [List.set_eq_of_length_le beyond]

private theorem set_last {α : Type} (values : List α) (index : ℕ) (value : α)
    (inside : index < values.length) (last : index + 1 = values.length) :
    values.set index value = values.take index ++ [value] := by
  have full : (values.set index value).take (index + 1) = values.set index value := by
    rw [List.take_eq_self_iff]
    simp only [List.length_set]
    omega
  rw [← full]
  exact take_set_successor values index value inside

private theorem chronological_set {α : Type} (values : List α) (index : ℕ) (value : α)
    (inside : index < values.length) :
    (values.set index value).drop ((index + 1) % values.length) ++
        (values.set index value).take ((index + 1) % values.length) =
      (values.drop index ++ values.take index).tail ++ [value] := by
  rw [List.drop_eq_getElem_cons inside, List.cons_append, List.tail_cons]
  by_cases last : index + 1 = values.length
  · rw [last, Nat.mod_self]
    simp only [List.drop_zero, List.take_zero, List.append_nil, List.drop_length,
      List.nil_append, set_last values index value inside last]
  · have smaller : index + 1 < values.length := by omega
    rw [Nat.mod_eq_of_lt smaller, List.drop_set, if_pos (by omega),
      take_set_successor values index value inside, List.append_assoc]

theorem updated_events (before after : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (position : before.position.val < 513)
    (ring : after.ring = before.ring.set before.position charge)
    (nextPosition : after.position.val = (before.position.val + 1) % 513) :
    events after = (events before).tail ++ [charge.events.val] := by
  have rotation := chronological_set before.ring.val before.position.val charge (by simpa using position)
  have history : chronological after = (chronological before).tail ++ [charge] := by
    simpa only [chronological, ring, Array.set_val_eq, nextPosition, before.ring.property,
      show (513#usize).val = 513 from rfl] using rotation
  simp only [events, history, List.map_append, List.map_cons, List.map_nil, List.map_tail,
    Ledger.chargeValue]

theorem install_events (before after : free_surface.ledger.Ledger)
    (charge : free_surface.CellCharge) (totals : free_surface.LedgerTotals)
    (position : before.position.val < 513)
    (actual : free_surface.ledger.Ledger.install before charge totals = ok after) :
    events after = (events before).tail ++ [charge.events.val] := by
  obtain ⟨expected, installed, ring, _, nextPosition, _⟩ := Ledger.install_total before charge totals position
  rw [actual] at installed
  cases installed
  exact updated_events before after charge position ring nextPosition

theorem next_events_sum (before : free_surface.ledger.Ledger) (charge : free_surface.CellCharge)
    (position : before.position.val < 513) :
    Ledger.sum .events (Ledger.nextRing before charge).val =
      (events before).tail.sum + charge.events.val := by
  obtain ⟨after, installed, ring, _, _, _⟩ :=
    Ledger.install_total before charge before.totals position
  have history := install_events before after charge before.totals position installed
  have sums := congrArg List.sum history
  rw [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at sums
  change Ledger.sum .events (chronological after) = _ at sums
  rw [chronological_sum, ring] at sums
  exact sums

theorem new_events (ledger : free_surface.ledger.Ledger)
    (actual : free_surface.ledger.Ledger.new = ok ledger) : events ledger = List.replicate 513 0 := by
  have fixed : free_surface.ledger.Ledger.new = ok
      ⟨Array.repeat 513#usize free_surface.ledger.ZERO_CHARGE, 0#usize, free_surface.ledger.ZERO_TOTALS⟩ := rfl
  rw [actual] at fixed
  cases fixed
  simp [events, chronological, Array.repeat_val, Ledger.chargeValue, free_surface.ledger.ZERO_CHARGE]

end Navier.FreeSurface.SuccessWindow
