import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! The actual history matcher is a total scan of the compared stored words.

All fixed coefficient slots and both stored stages are compared, including
inactive slots. Native float-to-bits fidelity remains the existing external
boundary; the generated model's bit projection is used without a new premise.
-/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.HistoryMatch

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response
open ArrayFacts

private noncomputable def decision (p : Prop) : Bool := by classical exact decide p

@[simp] private theorem decision_true (p : Prop) : decision p = true ↔ p := by
  simp [decision]

private def Verdict (call : Result Bool) (p : Prop) : Prop :=
  ∃ answer, call = ok answer ∧ (answer = true ↔ p)

private theorem verdict_decision {call : Result Bool} {p : Prop}
    (proved : Verdict call p) : call = ok (decision p) := by
  obtain ⟨answer, called, truth⟩ := proved
  rw [called]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decision_true] using truth

private theorem prefix_step {count : ℕ} (test : Fin count → Prop) (index : ℕ)
    (inside : index < count) :
    ((∀ query : Fin count, query.val < index → test query) ∧ test ⟨index, inside⟩) ↔
      ∀ query : Fin count, query.val < index + 1 → test query := by
  constructor
  · rintro ⟨before, here⟩ query bound
    by_cases same : query.val = index
    · have equal : query = ⟨index, inside⟩ := Fin.ext same
      simpa only [equal] using here
    · exact before query (by omega)
  · intro all
    refine ⟨fun query before => all query (by omega), all ⟨index, inside⟩ ?_⟩
    change index < index + 1
    omega

-- A Boolean scan may retain immutable copies in its state. The pack/cursor
-- equations keep those copies structural while one finite prefix grows.
private theorem scan {State Output : Type} (count : ℕ) (bounded : count ≤ 8)
    (pack : Bool → Usize → State) (cursor : State → Usize)
    (cursor_pack : ∀ same index, cursor (pack same index) = index)
    (output : Bool → Output) (test : Fin count → Prop)
    (body : State → Result (ControlFlow State Output))
    (step : ∀ (same : Bool) (index : Usize), (inside : index.val < count) →
      ∃ next, body (pack same index) =
          ok (.cont (pack next (small (index.val + 1) (by omega)))) ∧
        (next = true ↔ same = true ∧ test ⟨index.val, inside⟩))
    (finish : ∀ same index, index.val = count → body (pack same index) = ok (.done (output same)))
    (initial : Bool) :
    ∃ answer, loop body (pack initial 0#usize) = ok (output answer) ∧
      (answer = true ↔ initial = true ∧ ∀ query, test query) := by
  let invariant (state : State) : Prop := ∃ same index,
    state = pack same index ∧ index.val ≤ count ∧
      (same = true ↔ initial = true ∧ ∀ query : Fin count, query.val < index.val → test query)
  have verified : loop body (pack initial 0#usize) ⦃ result =>
      ∃ answer, result = output answer ∧ (answer = true ↔ initial = true ∧ ∀ query, test query) ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state => count - (cursor state).val)
      (inv := invariant)
    · intro state valid
      obtain ⟨same, index, state_eq, at_most, prior⟩ := valid
      have body_eq : body state = body (pack same index) := congrArg body state_eq
      by_cases inside : index.val < count
      · obtain ⟨next, called, truth⟩ := step same index inside
        rw [body_eq, called, spec_ok]
        constructor
        · refine ⟨next, small (index.val + 1) (by omega), rfl, ?_, ?_⟩
          · simp only [small_val]
            omega
          · simp only [small_val]
            rw [truth, prior, and_assoc, prefix_step test index.val inside]
        · simp only [state_eq, cursor_pack, small_val]
          omega
      · have at_end : index.val = count := by omega
        rw [body_eq, finish same index at_end, spec_ok]
        refine ⟨same, rfl, ?_⟩
        simpa only [at_end, Fin.isLt, forall_const, implies_true, and_true] using prior
    · refine ⟨initial, 0#usize, rfl, by simp, ?_⟩
      simp
  obtain ⟨result, called, answer, same, truth⟩ := spec_imp_exists verified
  exact ⟨answer, by simpa only [same] using called, truth⟩

def ValueEntryEqual (left right : ModeCoefficients) (phase : Fin 2) (index : Fin 8) : Prop :=
  (entry (entry left.poloidal index) phase).bits = (entry (entry right.poloidal index) phase).bits ∧
    (entry (entry left.transverse index) phase).bits = (entry (entry right.transverse index) phase).bits

def ValuePhaseEqual (left right : ModeCoefficients) (phase : Fin 2) : Prop :=
  (entry left.height phase).bits = (entry right.height phase).bits ∧
    ∀ index, ValueEntryEqual left right phase index

def ValuesEqual (left right : Array ModeCoefficients 3#usize) : Prop :=
  ∀ mode : Fin 3, ∀ phase : Fin 2, ValuePhaseEqual (entry left mode) (entry right mode) phase

private theorem value_entries_call (left right : ModeCoefficients) (phase : Usize)
    (phase_inside : phase.val < 2) (same : Bool) :
    ∃ answer, detail.same_values_loop0_loop0_loop0 same left right phase 0#usize =
        ok (answer, left, right) ∧
      (answer = true ↔ same = true ∧ ∀ index,
        ValueEntryEqual left right ⟨phase.val, phase_inside⟩ index) := by
  apply scan 8 (by decide)
    (fun answer index => (answer, left, right, index)) (fun state => state.2.2.2)
    (by intros; rfl) (fun answer => (answer, left, right))
    (ValueEntryEqual left right ⟨phase.val, phase_inside⟩)
    (fun state => detail.same_values_loop0_loop0_loop0.body phase state.1 state.2.1 state.2.2.1 state.2.2.2)
    ?_ ?_ same
  · intro answer index inside
    have active : index < MAX_VERTICAL := by simpa [MAX_VERTICAL] using inside
    let next := answer && decide
      ((entry (entry left.poloidal ⟨index.val, inside⟩) ⟨phase.val, phase_inside⟩).bits =
        (entry (entry right.poloidal ⟨index.val, inside⟩) ⟨phase.val, phase_inside⟩).bits ∧
       (entry (entry left.transverse ⟨index.val, inside⟩) ⟨phase.val, phase_inside⟩).bits =
        (entry (entry right.transverse ⟨index.val, inside⟩) ⟨phase.val, phase_inside⟩).bits)
    refine ⟨next, ?_, ?_⟩
    · cases answer <;>
        simp [detail.same_values_loop0_loop0_loop0.body, active, entry_call, inside,
          phase_inside, core.f64.F64.to_bits, add_one index inside, next]
      split_ifs <;> simp_all
    · dsimp only [next, ValueEntryEqual]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      rfl
  · intro answer index at_end
    have inactive : ¬index < MAX_VERTICAL := by simp [MAX_VERTICAL, at_end]
    simp [detail.same_values_loop0_loop0_loop0.body, inactive]

private theorem value_phases_call (left right : ModeCoefficients) (same : Bool) :
    Verdict (detail.same_values_loop0_loop0 same left right 0#usize)
      (same = true ∧ ∀ phase, ValuePhaseEqual left right phase) := by
  apply scan 2 (by decide)
    (fun answer index => (answer, left, right, index)) (fun state => state.2.2.2)
    (by intros; rfl) id (ValuePhaseEqual left right)
    (fun state => detail.same_values_loop0_loop0.body state.1 state.2.1 state.2.2.1 state.2.2.2)
    ?_ ?_ same
  · intro answer phase inside
    let next := answer && decide
      ((entry left.height ⟨phase.val, inside⟩).bits = (entry right.height ⟨phase.val, inside⟩).bits)
    obtain ⟨final, called, truth⟩ := value_entries_call left right phase inside next
    refine ⟨final, ?_, ?_⟩
    · have active : phase < 2#usize := by simpa using inside
      have small_inside : phase.val < 8 := by omega
      cases answer <;> dsimp only [next, Bool.and] at called
      all_goals
        simp [detail.same_values_loop0_loop0.body, active, entry_call, inside,
          core.f64.F64.to_bits, called, add_one phase small_inside]
    · rw [truth]
      dsimp only [next, ValuePhaseEqual]
      rw [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rfl
  · intro answer phase at_end
    have inactive : ¬phase < 2#usize := by simp [at_end]
    simp [detail.same_values_loop0_loop0.body, inactive]

theorem same_values_verdict (left right : Array ModeCoefficients 3#usize) :
    Verdict (detail.same_values left right) (ValuesEqual left right) := by
  have scanned := scan 3 (by decide)
    (fun answer index => (answer, index)) (fun state => state.2)
    (by intros; rfl) id
    (fun mode : Fin 3 => ∀ phase, ValuePhaseEqual (entry left mode) (entry right mode) phase)
    (fun state => detail.same_values_loop0.body left right state.1 state.2)
    (by
      intro answer mode inside
      obtain ⟨final, called, truth⟩ := value_phases_call
        (entry left ⟨mode.val, inside⟩) (entry right ⟨mode.val, inside⟩) answer
      refine ⟨final, ?_, truth⟩
      have active : mode < MODES := by simpa [free_surface.response.MODES] using inside
      have small_inside : mode.val < 8 := by omega
      simp [detail.same_values_loop0.body, active, entry_call, inside, called,
        add_one mode small_inside])
    (by
      intro answer mode at_end
      have inactive : ¬mode < MODES := by simp [free_surface.response.MODES, at_end]
      simp [detail.same_values_loop0.body, inactive]) true
  simpa [Verdict, detail.same_values, detail.same_values_loop0, ValuesEqual] using scanned

theorem same_values_call (left right : Array ModeCoefficients 3#usize) :
    detail.same_values left right = ok (decision (ValuesEqual left right)) :=
  verdict_decision (same_values_verdict left right)

def LoadEntryEqual (left right : Traction) (phase axis : Fin 2) : Prop :=
  (entry (entry left.shear axis) phase).bits = (entry (entry right.shear axis) phase).bits

def LoadPhaseEqual (left right : Traction) (phase : Fin 2) : Prop :=
  (entry left.normal phase).bits = (entry right.normal phase).bits ∧
    ∀ axis, LoadEntryEqual left right phase axis

def LoadsEqual (left right : Array Traction 3#usize) : Prop :=
  ∀ mode : Fin 3, ∀ phase : Fin 2, LoadPhaseEqual (entry left mode) (entry right mode) phase

private theorem load_entries_call (left right : Traction) (phase : Usize)
    (phase_inside : phase.val < 2) (same : Bool) :
    ∃ answer, detail.same_loads_loop0_loop0_loop0 same left right phase 0#usize =
        ok (answer, left, right) ∧
      (answer = true ↔ same = true ∧ ∀ axis,
        LoadEntryEqual left right ⟨phase.val, phase_inside⟩ axis) := by
  apply scan 2 (by decide)
    (fun answer index => (answer, left, right, index)) (fun state => state.2.2.2)
    (by intros; rfl) (fun answer => (answer, left, right))
    (LoadEntryEqual left right ⟨phase.val, phase_inside⟩)
    (fun state => detail.same_loads_loop0_loop0_loop0.body phase state.1 state.2.1 state.2.2.1 state.2.2.2)
    ?_ ?_ same
  · intro answer axis inside
    have active : axis < 2#usize := by simpa using inside
    have small_inside : axis.val < 8 := by omega
    let next := answer && decide
      ((entry (entry left.shear ⟨axis.val, inside⟩) ⟨phase.val, phase_inside⟩).bits =
        (entry (entry right.shear ⟨axis.val, inside⟩) ⟨phase.val, phase_inside⟩).bits)
    refine ⟨next, ?_, ?_⟩
    · cases answer <;>
        simp [detail.same_loads_loop0_loop0_loop0.body, active, entry_call, inside,
          phase_inside, core.f64.F64.to_bits, add_one axis small_inside, next]
    · dsimp only [next, LoadEntryEqual]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      rfl
  · intro answer axis at_end
    have inactive : ¬axis < 2#usize := by simp [at_end]
    simp [detail.same_loads_loop0_loop0_loop0.body, inactive]

private theorem load_phases_call (left right : Traction) (same : Bool) :
    Verdict (detail.same_loads_loop0_loop0 same left right 0#usize)
      (same = true ∧ ∀ phase, LoadPhaseEqual left right phase) := by
  apply scan 2 (by decide)
    (fun answer index => (answer, left, right, index)) (fun state => state.2.2.2)
    (by intros; rfl) id (LoadPhaseEqual left right)
    (fun state => detail.same_loads_loop0_loop0.body state.1 state.2.1 state.2.2.1 state.2.2.2)
    ?_ ?_ same
  · intro answer phase inside
    let next := answer && decide
      ((entry left.normal ⟨phase.val, inside⟩).bits = (entry right.normal ⟨phase.val, inside⟩).bits)
    obtain ⟨final, called, truth⟩ := load_entries_call left right phase inside next
    refine ⟨final, ?_, ?_⟩
    · have active : phase < 2#usize := by simpa using inside
      have small_inside : phase.val < 8 := by omega
      cases answer <;> dsimp only [next, Bool.and] at called
      all_goals
        simp [detail.same_loads_loop0_loop0.body, active, entry_call, inside,
          core.f64.F64.to_bits, called, add_one phase small_inside]
    · rw [truth]
      dsimp only [next, LoadPhaseEqual]
      rw [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rfl
  · intro answer phase at_end
    have inactive : ¬phase < 2#usize := by simp [at_end]
    simp [detail.same_loads_loop0_loop0.body, inactive]

theorem same_loads_verdict (left right : Array Traction 3#usize) :
    Verdict (detail.same_loads left right) (LoadsEqual left right) := by
  have scanned := scan 3 (by decide)
    (fun answer index => (answer, index)) (fun state => state.2)
    (by intros; rfl) id
    (fun mode : Fin 3 => ∀ phase, LoadPhaseEqual (entry left mode) (entry right mode) phase)
    (fun state => detail.same_loads_loop0.body left right state.1 state.2)
    (by
      intro answer mode inside
      obtain ⟨final, called, truth⟩ := load_phases_call
        (entry left ⟨mode.val, inside⟩) (entry right ⟨mode.val, inside⟩) answer
      refine ⟨final, ?_, truth⟩
      have active : mode < MODES := by simpa [free_surface.response.MODES] using inside
      have small_inside : mode.val < 8 := by omega
      simp [detail.same_loads_loop0.body, active, entry_call, inside, called,
        add_one mode small_inside])
    (by
      intro answer mode at_end
      have inactive : ¬mode < MODES := by simp [free_surface.response.MODES, at_end]
      simp [detail.same_loads_loop0.body, inactive]) true
  simpa [Verdict, detail.same_loads, detail.same_loads_loop0, LoadsEqual] using scanned

theorem same_loads_call (left right : Array Traction 3#usize) :
    detail.same_loads left right = ok (decision (LoadsEqual left right)) :=
  verdict_decision (same_loads_verdict left right)

theorem same_values_true_iff (left right : Array ModeCoefficients 3#usize) :
    detail.same_values left right = ok true ↔ ValuesEqual left right := by
  rw [same_values_call]
  simp

theorem same_loads_true_iff (left right : Array Traction 3#usize) :
    detail.same_loads left right = ok true ↔ LoadsEqual left right := by
  rw [same_loads_call]
  simp

def ParametersEqual (left right : Parameters) : Prop :=
  entry left.bits ⟨0, by decide⟩ = entry right.bits ⟨0, by decide⟩ ∧
    entry left.bits ⟨1, by decide⟩ = entry right.bits ⟨1, by decide⟩ ∧
    entry left.bits ⟨2, by decide⟩ = entry right.bits ⟨2, by decide⟩ ∧
    entry left.bits ⟨3, by decide⟩ = entry right.bits ⟨3, by decide⟩ ∧
    entry left.bits ⟨4, by decide⟩ = entry right.bits ⟨4, by decide⟩ ∧
    entry left.bits ⟨5, by decide⟩ = entry right.bits ⟨5, by decide⟩

/-- Exactly the fields read by the generated matcher. Neither receipt diagnostics
nor operator matrices, history steps or surviving masks occur in this predicate. -/
def PhysicalFieldsEqual (history : detail.CommitHistory) (receipt : Receipt) : Prop :=
  ParametersEqual history.«parameters» receipt.operator.«parameters» ∧
    history.order.poloidal = receipt.operator.order.poloidal ∧
    history.order.transverse = receipt.operator.order.transverse ∧
    history.method = receipt.method ∧
    history.start.bits = receipt.start.bits ∧ history.duration.bits = receipt.duration.bits ∧
    (entry history.stage_times ⟨0, by decide⟩).bits = (entry receipt.stage_times ⟨0, by decide⟩).bits ∧
    (entry history.stage_times ⟨1, by decide⟩).bits = (entry receipt.stage_times ⟨1, by decide⟩).bits ∧
    ValuesEqual history.source receipt.source ∧
    ValuesEqual (entry history.stages ⟨0, by decide⟩) (entry receipt.stages ⟨0, by decide⟩) ∧
    ValuesEqual (entry history.stages ⟨1, by decide⟩) (entry receipt.stages ⟨1, by decide⟩) ∧
    LoadsEqual history.start_load receipt.start_load ∧ LoadsEqual history.end_load receipt.end_load

private theorem read2_zero {T : Type} (values : Array T 2#usize) :
    Array.index_usize values 0#usize = ok (entry values ⟨0, by decide⟩) :=
  entry_call values 0#usize (by decide)

private theorem read2_one {T : Type} (values : Array T 2#usize) :
    Array.index_usize values 1#usize = ok (entry values ⟨1, by decide⟩) :=
  entry_call values 1#usize (by decide)

private theorem read6_zero {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 0#usize = ok (entry values ⟨0, by decide⟩) :=
  entry_call values 0#usize (by decide)

private theorem read6_one {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 1#usize = ok (entry values ⟨1, by decide⟩) :=
  entry_call values 1#usize (by decide)

private theorem read6_two {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 2#usize = ok (entry values ⟨2, by decide⟩) :=
  entry_call values 2#usize (by decide)

private theorem read6_three {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 3#usize = ok (entry values ⟨3, by decide⟩) :=
  entry_call values 3#usize (by decide)

private theorem read6_four {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 4#usize = ok (entry values ⟨4, by decide⟩) :=
  entry_call values 4#usize (by decide)

private theorem read6_five {T : Type} (values : Array T 6#usize) :
    Array.index_usize values 5#usize = ok (entry values ⟨5, by decide⟩) :=
  entry_call values 5#usize (by decide)

private theorem decide_decision (p : Prop) [Decidable p] : decide p = decision p := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, decision_true]

private theorem guard_decision (p q : Prop) [Decidable p] :
    (if p then (ok (decision q) : Result Bool) else ok false) = ok (decision (p ∧ q)) := by
  by_cases here : p <;> simp [here, decision]

theorem matches_call (history : detail.CommitHistory) (receipt : Receipt) :
    detail.CommitHistory.matches history receipt = ok (decision (PhysicalFieldsEqual history receipt)) := by
  cases hm : history.method <;> cases rm : receipt.method
  all_goals
    simp only [detail.CommitHistory.matches, hm, rm, read2_zero, read2_one,
      read6_zero, read6_one, read6_two, read6_three, read6_four, read6_five,
      core.f64.F64.to_bits, same_values_call, same_loads_call, bind_tc_ok,
      decide_decision, decision_true, guard_decision, ite_self]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decision_true, PhysicalFieldsEqual, ParametersEqual, hm, rm,
      reduceCtorEq, true_and, false_and, and_false, and_assoc, Bool.false_eq_true]

/-- Successful true authenticates every compared physical word, for arbitrary
fixed-array data. It does not authenticate the fields excluded above. -/
theorem matches_true_iff (history : detail.CommitHistory) (receipt : Receipt) :
    detail.CommitHistory.matches history receipt = ok true ↔ PhysicalFieldsEqual history receipt := by
  rw [matches_call]
  simp

theorem matches_false_iff (history : detail.CommitHistory) (receipt : Receipt) :
    detail.CommitHistory.matches history receipt = ok false ↔ ¬PhysicalFieldsEqual history receipt := by
  rw [matches_call]
  simp [decision]

theorem matches_total (history : detail.CommitHistory) (receipt : Receipt) :
    ∃ answer, detail.CommitHistory.matches history receipt = ok answer :=
  ⟨decision (PhysicalFieldsEqual history receipt), matches_call history receipt⟩

theorem ignored_fields (history : detail.CommitHistory) (receipt : Receipt)
    (steps : U64) (surviving : VerticalOrder) (diagnostics : measure.Diagnostics)
    (matrices : Array operator.ModeMatrices 3#usize) :
    detail.CommitHistory.matches {history with steps, surviving}
        {receipt with diagnostics, operator := {receipt.operator with matrices}} =
      detail.CommitHistory.matches history receipt := by
  rw [matches_call, matches_call]
  rfl

end Navier.FreeSurfaceResponseDetailSource.HistoryMatch
