import Navier.FreeSurfaceResponseDetailSource.Capture
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Source.Funs

/-! The native preview reads the current transverse words and applies the transfer mask. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophyPredictionSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open free_surface.response free_surface.response.vertical_enstrophy
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseDetailSource.WordPartition (retained discarded)
open Navier.FreeSurfaceResponseSource.Capture (phaseBits finiteWord finiteWord_val)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private abbrev Row := Array U64 8#usize
private abbrev Values := Array (Array F64 2#usize) 8#usize
private abbrev PhaseState := Row × Usize

private theorem to_bits_call (value : F64) : core.f64.F64.to_bits value = ok value.bits := by
  rfl

private theorem phaseBits_entry (values : Values) (phase : Fin 2) (index : Fin 8) :
    entry (phaseBits values phase) index = (entry (entry values index) phase).bits := by
  fin_cases index <;> rfl

private def PhasePrefix (values : Values) (phase : Fin 2) (state : PhaseState) : Prop :=
  state.2.val ≤ 8 ∧ ∀ i : Fin 8, i.val < state.2.val →
    entry state.1 i = (entry (entry values i) phase).bits

private def advancePhase (values : Values) (phase : Fin 2) (state : PhaseState)
    (inside : state.2.val < 8) : PhaseState :=
  let bits := (entry (entry values ⟨state.2.val, inside⟩) phase).bits
  (state.1.set state.2 bits, small (state.2.val + 1) (by omega))

private theorem phase_body_active (values : Values) (phase : Fin 2) (state : PhaseState)
    (inside : state.2.val < 8) :
    transfer.phase_words_loop.body values (finiteWord phase (by decide)) state.1 state.2 =
      ok (.cont (advancePhase values phase state inside)) := by
  have active : state.2 < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
  have phaseBound : (finiteWord phase (by decide)).val < (2#usize).val := phase.isLt
  unfold transfer.phase_words_loop.body
  simp only [if_pos active, entry_call values state.2 inside, bind_tc_ok,
    entry_call _ _ phaseBound, to_bits_call,
    update_call state.1 state.2 inside, add_one state.2 inside, advancePhase, finiteWord_val]
  rfl

private theorem advance_phase_prefix (values : Values) (phase : Fin 2) (state : PhaseState)
    (valid : PhasePrefix values phase state) (inside : state.2.val < 8) :
    PhasePrefix values phase (advancePhase values phase state inside) := by
  refine ⟨by simp only [advancePhase, small_val]; omega, ?_⟩
  intro i visited
  simp only [advancePhase, small_val] at visited
  simp only [advancePhase, entry_set]
  by_cases same : i.val = state.2.val
  · rw [if_pos same]
    have equal : i = ⟨state.2.val, inside⟩ := Fin.ext same
    rw [equal]
    rfl
  · rw [if_neg same]
    exact valid.2 i (by omega)

private theorem phase_words_call (values : Values) (phase : Fin 2) :
    transfer.phase_words values (finiteWord phase (by decide)) = ok (phaseBits values phase) := by
  have verified :
      loop (fun state : PhaseState =>
          transfer.phase_words_loop.body values (finiteWord phase (by decide)) state.1 state.2)
        (Array.repeat 8#usize 0#u64, 0#usize) ⦃ output => output = phaseBits values phase ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : PhaseState => 8 - state.2.val)
      (inv := PhasePrefix values phase)
    · intro state valid
      by_cases inside : state.2.val < 8
      · rw [phase_body_active values phase state inside, spec_ok]
        refine ⟨advance_phase_prefix values phase state valid inside, ?_⟩
        simp only [advancePhase, small_val]
        omega
      · have atEnd : state.2.val = 8 := by have := valid.1; omega
        have inactive : ¬ state.2 < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
        simp only [transfer.phase_words_loop.body, if_neg inactive, spec_ok]
        apply array_ext
        intro i
        rw [phaseBits_entry]
        exact valid.2 i (by rw [atEnd]; exact i.isLt)
    · exact ⟨by decide, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨output, called, same⟩ := spec_imp_exists verified
  simpa only [same, transfer.phase_words, transfer.phase_words_loop] using called

def orderWords (order : VerticalOrder) : Array Usize 2#usize :=
  Array.make 2#usize [order.poloidal, order.transverse]

def clippedOrder (source target : VerticalOrder) : VerticalOrder where
  poloidal := if source.poloidal < target.poloidal then source.poloidal else target.poloidal
  transverse := if source.transverse < target.transverse then source.transverse else target.transverse

theorem surviving_order_call (source target : VerticalOrder) :
    detail.surviving_order source target = ok (clippedOrder source target) := by
  unfold detail.surviving_order clippedOrder
  by_cases poloidal : source.poloidal < target.poloidal <;>
    by_cases transverse : source.transverse < target.transverse <;>
    simp [poloidal, transverse]

theorem clipped_order (source target : VerticalOrder) :
    (clippedOrder source target).poloidal.val = min source.poloidal.val target.poloidal.val ∧
    (clippedOrder source target).transverse.val = min source.transverse.val target.transverse.val := by
  constructor <;> simp only [clippedOrder]
  all_goals
    split_ifs with h
    · rw [Nat.min_eq_left (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp h))]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt fun lt => h ((UScalar.lt_equiv _ _).mpr lt))]

private theorem split_same (row : Row) (old new : Usize) :
    detail.words.split_vertical_words row old new =
      NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.words.split_vertical_words row old new := by
  unfold detail.words.split_vertical_words detail.words.split_vertical_words_loop
    detail.words.split_vertical_words_loop.body
    NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.words.split_vertical_words
    NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.words.split_vertical_words_loop
    NavierFreeSurfaceResponseDetailSource.free_surface.response.detail.words.split_vertical_words_loop.body
  delta MAX_VERTICAL NavierFreeSurfaceResponseDetailSource.free_surface.response.MAX_VERTICAL
  rfl

private theorem split_call (row : Row) (old new : Usize)
    (oldBound : old.val ≤ 8) (newBound : new.val ≤ 8) :
    detail.words.split_vertical_words row old new =
      ok (some ⟨retained row old new, discarded row old new⟩) := by
  rw [split_same]
  exact Navier.FreeSurfaceResponseDetailSource.WordPartition.split_call row old new oldBound newBound

private def modeWords (values : ModeCoefficients) (old new : Usize) : transfer.TransverseMode :=
  let cosine := phaseBits values.transverse 0
  let sine := phaseBits values.transverse 1
  { source := Array.make 2#usize [cosine, sine],
    target := Array.make 2#usize [retained cosine old new, retained sine old new] }

private theorem capture_mode_call (values : ModeCoefficients) (old new : Usize)
    (oldBound : old.val ≤ 8) (newBound : new.val ≤ 8) :
    transfer.capture_mode values old new = ok (some (modeWords values old new)) := by
  have cosine := phase_words_call values.transverse (0 : Fin 2)
  have sine := phase_words_call values.transverse (1 : Fin 2)
  change transfer.phase_words values.transverse 0#usize = _ at cosine
  change transfer.phase_words values.transverse 1#usize = _ at sine
  simp only [transfer.capture_mode, cosine, sine, bind_tc_ok, split_call _ _ _ oldBound newBound]
  rfl

private theorem capture_mode_refuses (values : ModeCoefficients) (old new : Usize)
    (outside : 8 < old.val ∨ 8 < new.val) :
    transfer.capture_mode values old new = ok none := by
  have cosine := phase_words_call values.transverse (0 : Fin 2)
  have sine := phase_words_call values.transverse (1 : Fin 2)
  change transfer.phase_words values.transverse 0#usize = _ at cosine
  change transfer.phase_words values.transverse 1#usize = _ at sine
  simp only [transfer.capture_mode, cosine, sine, bind_tc_ok, split_same,
    Navier.FreeSurfaceResponseDetailSource.WordPartition.split_refuses _ _ _ outside]

def selectedWords (source : State) (target : Operator) (surviving : VerticalOrder) :
    transfer.VerticalEnstrophyTransferWords :=
  let old := source.operator.order.transverse
  let new := target.order.transverse
  let first := modeWords (entry source.values (0 : Fin 3)) old new
  let second := modeWords (entry source.values (1 : Fin 3)) old new
  let third := modeWords (entry source.values (2 : Fin 3)) old new
  { «parameters» := source.operator.«parameters».bits,
    endpoint_time := source.time.bits, steps := source.steps,
    source_order := orderWords source.operator.order, target_order := orderWords target.order,
    source_surviving := orderWords surviving, target_surviving := orderWords (clippedOrder surviving target.order),
    source_transverse := Array.make 3#usize [first.source, second.source, third.source],
    target_transverse := Array.make 3#usize [first.target, second.target, third.target] }

theorem capture_call (source : State) (target : Operator) (surviving : VerticalOrder)
    (oldBound : source.operator.order.transverse.val ≤ 8) (newBound : target.order.transverse.val ≤ 8) :
    transfer.capture_words source target surviving = ok (some (selectedWords source target surviving)) := by
  simp only [transfer.capture_words, entry_call source.values 0#usize (by decide),
    entry_call source.values 1#usize (by decide), entry_call source.values 2#usize (by decide),
    capture_mode_call _ _ _ oldBound newBound, bind_tc_ok, surviving_order_call, to_bits_call]
  rfl

theorem capture_admitted (source : State) (target : Operator) (surviving : VerticalOrder)
    (words : transfer.VerticalEnstrophyTransferWords)
    (actual : transfer.capture_words source target surviving = ok (some words)) :
    source.operator.order.transverse.val ≤ 8 ∧ target.order.transverse.val ≤ 8 := by
  by_contra outside
  have refused : 8 < source.operator.order.transverse.val ∨ 8 < target.order.transverse.val := by
    rcases not_and_or.mp outside with old | new
    · exact Or.inl (Nat.lt_of_not_ge old)
    · exact Or.inr (Nat.lt_of_not_ge new)
  simp only [transfer.capture_words, entry_call source.values 0#usize (by decide), bind_tc_ok,
    capture_mode_refuses _ _ _ refused] at actual
  cases actual

structure Selection (source : State) (target : Operator) (surviving : VerticalOrder)
    (words : transfer.VerticalEnstrophyTransferWords) : Prop where
  parameters : words.«parameters» = source.operator.«parameters».bits
  endpoint_time : words.endpoint_time = source.time.bits
  steps : words.steps = source.steps
  source_order : entry words.source_order (1 : Fin 2) = source.operator.order.transverse
  target_order : entry words.target_order (1 : Fin 2) = target.order.transverse
  source_poloidal_order : entry words.source_order (0 : Fin 2) = source.operator.order.poloidal
  target_poloidal_order : entry words.target_order (0 : Fin 2) = target.order.poloidal
  source_surviving : words.source_surviving = orderWords surviving
  target_surviving : words.target_surviving = orderWords (clippedOrder surviving target.order)
  source_rows : ∀ mode phase, entry (entry words.source_transverse mode) phase =
    phaseBits (entry source.values mode).transverse phase
  target_rows : ∀ mode phase, entry (entry words.target_transverse mode) phase =
    retained (entry (entry words.source_transverse mode) phase)
      source.operator.order.transverse target.order.transverse

theorem capture_successful (source : State) (target : Operator) (surviving : VerticalOrder)
    (words : transfer.VerticalEnstrophyTransferWords)
    (actual : transfer.capture_words source target surviving = ok (some words)) :
    Selection source target surviving words := by
  obtain ⟨oldBound, newBound⟩ := capture_admitted source target surviving words actual
  rw [capture_call source target surviving oldBound newBound] at actual
  cases actual
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals intro mode phase; fin_cases mode <;> fin_cases phase <;> rfl

end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
