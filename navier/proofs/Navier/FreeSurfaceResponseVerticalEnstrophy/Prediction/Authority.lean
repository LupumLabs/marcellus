import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Prefix
import Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction.Source.Funs
import Navier.FreeSurfaceResponseDetailSource.HistoryMatch

/-! A successful detail validation authenticates the current coefficient words
against the cumulative prefix of the original committed receipt. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophyPredictionSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction

open free_surface.response
open Navier.FreeSurfaceResponseDetailSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSource.Capture (phaseBits)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private noncomputable def decision (p : Prop) : Bool := by
  classical
  exact decide p

@[simp] private theorem decision_true (p : Prop) : decision p = true ↔ p := by
  simp [decision]

@[simp] private theorem stored_bits (value : F64) : core.f64.F64.to_bits value = ok value.bits := rfl

private theorem decide_decision (p : Prop) [Decidable p] : decide p = decision p :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem guard_decision (p q : Prop) [Decidable p] :
    (if p then (ok (decision q) : Result Bool) else ok false) = ok (decision (p ∧ q)) := by
  by_cases h : p <;> simp [h, decision]

private theorem decision_and (same : Bool) (p : Prop) :
    decision (same = true ∧ p) = (same && decision p) :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem prefix_step {count : ℕ} (test : Fin count → Prop) (index : ℕ)
    (active : index < count) :
    ((∀ i : Fin count, i.val < index → test i) ∧ test ⟨index, active⟩) ↔
      ∀ i : Fin count, i.val < index + 1 → test i := by
  constructor
  · rintro ⟨before, here⟩ i bound
    by_cases same : i.val = index
    · have equal : i = ⟨index, active⟩ := Fin.ext same
      simpa only [equal] using here
    · exact before i (by omega)
  · intro all
    exact ⟨fun i h => all i (by omega), all ⟨index, active⟩ (by change index < index + 1; omega)⟩

-- The scan's accumulator may retain the unchanged order alongside the cursor.
private theorem scan {State Output : Type} (count : ℕ) (bounded : count ≤ 8)
    (test : Fin count → Prop) (pack : Bool → Usize → State) (cursor : State → Usize)
    (cursor_pack : ∀ same index, cursor (pack same index) = index) (output : Bool → Output)
    (body : State → Result (ControlFlow State Output))
    (step : ∀ (same : Bool) (index : Usize), (active : index.val < count) →
      body (pack same index) = ok (.cont (pack (same && decision (test ⟨index.val, active⟩))
        (small (index.val + 1) (by omega)))))
    (finish : ∀ same index, index.val = count → body (pack same index) = ok (.done (output same)))
    (initial : Bool) :
    loop body (pack initial 0#usize) = ok (output (decision (initial = true ∧ ∀ i, test i))) := by
  let inv (state : State) : Prop := ∃ same index,
    state = pack same index ∧ index.val ≤ count ∧
      (same = true ↔ initial = true ∧ ∀ i : Fin count, i.val < index.val → test i)
  have verified : loop body (pack initial 0#usize)
      ⦃ result => result = output (decision (initial = true ∧ ∀ i, test i)) ⦄ := by
    apply loop.spec_decr_nat (measure := fun state => count - (cursor state).val) (inv := inv)
    · intro state valid
      obtain ⟨same, index, state_eq, limit, previous⟩ := valid
      have body_eq := congrArg body state_eq
      by_cases active : index.val < count
      · rw [body_eq, step same index active, spec_ok]
        constructor
        · refine ⟨_, _, rfl, by simp only [small_val]; omega, ?_⟩
          simp only [Bool.and_eq_true, decision_true, small_val]
          rw [previous, and_assoc, prefix_step test index.val active]
        · simp only [state_eq, cursor_pack, small_val]
          omega
      · have at_end : index.val = count := by omega
        rw [body_eq, finish same index at_end, spec_ok]
        apply congrArg output
        apply Bool.eq_iff_iff.mpr
        simpa only [decision_true, at_end, Fin.isLt, true_implies] using previous
    · refine ⟨initial, 0#usize, rfl, by simp, ?_⟩
      simp
  obtain ⟨result, called, same⟩ := spec_imp_exists verified
  simpa only [same] using called

private abbrev Sector := Array (Array F64 2#usize) 8#usize

private def sectorEntryMatches (current previous : Sector) (phase : Fin 2) (kept : Usize)
    (i : Fin 8) : Prop :=
  (entry (entry current i) phase).bits =
    if i.val < kept.val then (entry (entry previous i) phase).bits else 0#u64

private def sectorMatches (current previous : Sector) (phase : Fin 2) (kept : Usize) : Prop :=
  ∀ i, sectorEntryMatches current previous phase kept i

private def phaseMatches (current previous : ModeCoefficients) (phase : Fin 2)
    (kept : VerticalOrder) : Prop :=
  (entry current.height phase).bits = (entry previous.height phase).bits ∧
    sectorMatches current.poloidal previous.poloidal phase kept.poloidal ∧
    sectorMatches current.transverse previous.transverse phase kept.transverse

private def endpointMatches (current previous : Array ModeCoefficients 3#usize)
    (kept : VerticalOrder) : Prop :=
  ∀ mode : Fin 3, ∀ phase : Fin 2, phaseMatches (entry current mode) (entry previous mode) phase kept

private theorem sector_call (current previous : Sector) (phase kept : Usize)
    (phase_inside : phase.val < 2) :
    detail.same_endpoint_sector current previous phase kept =
      ok (decision (sectorMatches current previous ⟨phase.val, phase_inside⟩ kept)) := by
  have verified := scan 8 (by decide)
    (sectorEntryMatches current previous ⟨phase.val, phase_inside⟩ kept)
    Prod.mk Prod.snd (by intros; rfl) id
    (fun state => detail.same_endpoint_sector_loop.body current previous phase kept state.1 state.2)
    (by
      intro same index inside
      have active : index < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
      by_cases retained : index < kept
      · have retained_val := (UScalar.lt_equiv _ _).mp retained
        cases same <;>
          simp [detail.same_endpoint_sector_loop.body, active, retained, entry_call, inside,
            phase_inside, stored_bits, add_one index inside, sectorEntryMatches,
            retained_val, decide_decision]
        rfl
      · have retained_val := mt (UScalar.lt_equiv _ _).mpr retained
        cases same <;>
          simp [detail.same_endpoint_sector_loop.body, active, retained, entry_call, inside,
            phase_inside, stored_bits, add_one index inside, sectorEntryMatches,
            retained_val, decide_decision]
        rfl)
    (by
      intro same index at_end
      have inactive : ¬index < MAX_VERTICAL := by simp [MAX_VERTICAL, at_end]
      simp [detail.same_endpoint_sector_loop.body, inactive]) true
  simpa [detail.same_endpoint_sector, detail.same_endpoint_sector_loop, sectorMatches] using verified

private theorem phase_call (current previous : ModeCoefficients) (kept : VerticalOrder)
    (same : Bool) :
    detail.same_endpoint_loop0_loop0 kept same current previous 0#usize =
      ok (kept, decision (same = true ∧ ∀ phase, phaseMatches current previous phase kept)) := by
  have verified := scan 2 (by decide)
    (fun phase => phaseMatches current previous phase kept)
    Prod.mk Prod.snd (by intros; rfl) (fun answer => (kept, answer))
    (fun state => detail.same_endpoint_loop0_loop0.body kept current previous state.1 state.2)
    (by
      intro prior phase inside
      have active : phase < 2#usize := by simpa using inside
      have small_inside : phase.val < 8 := by omega
      have current_height := entry_call current.height phase inside
      have previous_height := entry_call previous.height phase inside
      have poloidal := sector_call current.poloidal previous.poloidal phase kept.poloidal inside
      have transverse := sector_call current.transverse previous.transverse phase kept.transverse inside
      by_cases height_equal :
        (entry current.height ⟨phase.val, inside⟩).bits =
          (entry previous.height ⟨phase.val, inside⟩).bits <;>
        by_cases poloidal_equal :
          sectorMatches current.poloidal previous.poloidal ⟨phase.val, inside⟩ kept.poloidal <;>
        cases prior <;>
        simp [detail.same_endpoint_loop0_loop0.body, active, current_height, previous_height,
          poloidal, transverse, add_one phase small_inside, phaseMatches, decision,
          height_equal, poloidal_equal] <;> tauto)
    (by
      intro prior phase at_end
      have inactive : ¬phase < 2#usize := by simp [at_end]
      simp [detail.same_endpoint_loop0_loop0.body, inactive]) same
  simpa only [detail.same_endpoint_loop0_loop0] using verified

private theorem endpoint_call (current previous : Array ModeCoefficients 3#usize)
    (kept : VerticalOrder) :
    detail.same_endpoint current previous kept = ok (decision (endpointMatches current previous kept)) := by
  have verified := scan 3 (by decide)
    (fun mode => ∀ phase, phaseMatches (entry current mode) (entry previous mode) phase kept)
    (fun same index => (kept, same, index)) (fun state => state.2.2) (by intros; rfl) id
    (fun state => detail.same_endpoint_loop0.body current previous state.1 state.2.1 state.2.2)
    (by
      intro same mode inside
      have active : mode < MODES := by simpa [free_surface.response.MODES] using inside
      have small_inside : mode.val < 8 := by omega
      simp [detail.same_endpoint_loop0.body, active, entry_call, inside, phase_call,
        add_one mode small_inside, decision_and]
      rfl)
    (by
      intro same mode at_end
      have inactive : ¬mode < MODES := by simp [free_surface.response.MODES, at_end]
      simp [detail.same_endpoint_loop0.body, inactive]) true
  simpa [detail.same_endpoint, detail.same_endpoint_loop0, endpointMatches] using verified

private theorem parameter_word_equality (left right : Parameters) :
    HistoryMatch.ParametersEqual left right ↔ left.bits = right.bits := by
  constructor
  · rintro ⟨first, second, third, fourth, fifth, sixth⟩
    apply array_ext
    intro i
    fin_cases i <;> assumption
  · intro same
    simp [HistoryMatch.ParametersEqual, same]

private theorem parameters_call (left right : Parameters) :
    detail.same_parameters left right = ok (decision (left.bits = right.bits)) := by
  rw [← parameter_word_equality left right]
  simp (disch := decide) only [detail.same_parameters, entry_call, bind_tc_ok, decide_decision,
    guard_decision, HistoryMatch.ParametersEqual]
  rfl

private theorem kept_order_call (original surviving : VerticalOrder) :
    ∃ kept, detail.surviving_order original surviving = ok kept ∧
      kept.transverse.val = min original.transverse.val surviving.transverse.val := by
  let p := if original.poloidal < surviving.poloidal then original.poloidal else surviving.poloidal
  let t := if original.transverse < surviving.transverse then original.transverse
    else surviving.transverse
  refine ⟨⟨p, t⟩, ?_, ?_⟩
  · by_cases hp : original.poloidal < surviving.poloidal <;>
      by_cases ht : original.transverse < surviving.transverse <;>
      simp [detail.surviving_order, p, t, hp, ht]
  · by_cases ht : original.transverse < surviving.transverse
    · have h := (UScalar.lt_equiv _ _).mp ht
      simp [t, ht, min_eq_left h.le]
    · have h := Nat.le_of_not_gt (mt (UScalar.lt_equiv _ _).mpr ht)
      simp [t, ht, min_eq_right h]

private theorem phase_bits_entry (values : Sector) (phase : Fin 2) (i : Fin 8) :
    entry (phaseBits values phase) i = (entry (entry values i) phase).bits := by
  fin_cases i <;> rfl

structure Authority (source : State) (target : Operator) (receipt : Receipt)
    (history : detail.CommitHistory) : Prop where
  source_history : source.history = some history
  source_parameters : source.operator.«parameters».bits = receipt.operator.«parameters».bits
  target_parameters : target.«parameters».bits = receipt.operator.«parameters».bits
  endpoint_time : source.time.bits = (Commit.endpointTime receipt).bits
  steps : source.steps = history.steps
  history_match : HistoryMatch.PhysicalFieldsEqual history receipt
  transverse : ∀ mode : Fin 3, ∀ phase : Fin 2,
    phaseBits (entry source.values mode).transverse phase =
      WordPartition.retained (originalPhaseWords receipt mode phase)
        receipt.operator.order.transverse history.surviving.transverse

private theorem endpoint_transverse (source : State) (receipt : Receipt) (kept surviving : VerticalOrder)
    (authenticated : endpointMatches source.values (Commit.endpoint receipt) kept)
    (kept_transverse : kept.transverse.val =
      min receipt.operator.order.transverse.val surviving.transverse.val)
    (mode : Fin 3) (phase : Fin 2) :
    phaseBits (entry source.values mode).transverse phase =
      WordPartition.retained (originalPhaseWords receipt mode phase)
        receipt.operator.order.transverse surviving.transverse := by
  apply array_ext
  intro i
  simp only [originalPhaseWords, WordPartition.retained_entry, phase_bits_entry]
  have same := (authenticated mode phase).2.2 i
  simpa only [sectorEntryMatches, kept_transverse, Nat.lt_min] using same

/-- Every successful native admission binds the input state, candidate owner,
and common handoff instant to the actual original receipt. -/
theorem validation_successful (source : State) (target : Operator) (receipt : Receipt)
    (history : detail.CommitHistory)
    (accepted : detail.validate_detail_transfer source target receipt = ok (.Ok history)) :
    Authority source target receipt history := by
  have target_words : source.operator.«parameters».bits = target.«parameters».bits := by
    by_contra mismatch
    simp [detail.validate_detail_transfer, parameters_call, decision, mismatch] at accepted
  have target_checked :
      detail.same_parameters source.operator.«parameters» target.«parameters» = ok true := by
    simp [parameters_call, target_words]
  cases state_history : source.history with
  | none =>
    simp [detail.validate_detail_transfer, target_checked, state_history] at accepted
  | some stored =>
    have source_words : source.operator.«parameters».bits = receipt.operator.«parameters».bits := by
      by_contra mismatch
      have refused :
          detail.same_parameters source.operator.«parameters» receipt.operator.«parameters» = ok false := by
        simp [parameters_call, decision, mismatch]
      simp [detail.validate_detail_transfer, target_checked, state_history, refused] at accepted
    have source_checked :
        detail.same_parameters source.operator.«parameters» receipt.operator.«parameters» = ok true := by
      simp [parameters_call, source_words]
    obtain ⟨answer, matched⟩ := HistoryMatch.matches_total stored receipt
    have compared : detail.CommitHistory.matches stored receipt = ok answer := by
      with_unfolding_all exact matched
    have accepted_history : answer = true := by
      cases answer
      · simp [detail.validate_detail_transfer, target_checked, state_history, source_checked,
          compared] at accepted
      · rfl
    have physical := (HistoryMatch.matches_true_iff stored receipt).mp (accepted_history ▸ matched)
    obtain ⟨kept, kept_call, kept_transverse⟩ := kept_order_call receipt.operator.order stored.surviving
    have stage_count : Method.stages receipt.method = ok (Commit.stageWord receipt.method) :=
      Commit.stages_call receipt.method
    have last_stage : Receipt.endpoint receipt = ok (Commit.endpoint receipt) := Commit.endpoint_call receipt
    simp [detail.validate_detail_transfer, target_checked, state_history, source_checked,
      compared, accepted_history, kept_call, stage_count,
      Commit.endpoint_sub, Commit.endpoint_time_call, last_stage, endpoint_call] at accepted
    by_cases time_eq : source.time.bits.val = (Commit.endpointTime receipt).bits.val <;>
      by_cases steps_eq : source.steps.val = stored.steps.val <;>
      by_cases words_eq : endpointMatches source.values (Commit.endpoint receipt) kept <;>
      simp [time_eq, steps_eq, words_eq] at accepted
    subst history
    exact ⟨state_history, source_words, target_words.symm.trans source_words,
      UScalar.eq_imp _ _ time_eq, UScalar.eq_imp _ _ steps_eq, physical,
      endpoint_transverse source receipt kept stored.surviving words_eq kept_transverse⟩

end Navier.FreeSurfaceResponseVerticalEnstrophy.Prediction
