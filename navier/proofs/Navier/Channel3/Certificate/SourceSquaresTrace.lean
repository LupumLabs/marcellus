import Navier.Channel3.Certificate.SourceSquaresStep

/-! Source-body factorization and finite composition for every cancellation
observation trace. The Atomic value projection is only a single-observation
adapter; no fixed flag or concurrent-memory adequacy is assumed here. -/

open Aeneas Aeneas.Std Result WP
open Navier.Channel3.Certificate.SourceSquaresBridge
open Navier.Channel3.Certificate.SourceSquaresPrefix
open Navier.Channel3.Certificate.SourceSquaresStep

namespace Navier.Channel3.Certificate.SourceSquaresTrace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Cancellation := Option NavierChannel3SquaresSource.cartesian.channel3.ChannelCancellation3
abbrev State := Sum × U64 × Usize
abbrev Returned := Sum × U64 × core.result.Result Bool Core.StageMomentumSquares3Error
abbrev Flow := ControlFlow State Returned

def poll (cancellation : Cancellation) : Result Bool :=
  match cancellation with
  | none => ok false
  | some handle => NavierChannel3SquaresSource.cartesian.channel3.ChannelCancellation3.is_cancelled handle

/-- Exactly the emitted continuation after one external Boolean observation. -/
def afterObservation (prepared : Prepared) (stage : Usize) (state : State) (observed : Bool) : Result Flow := do
  let transition ← Core.step_row prepared stage state.1 state.2.1 observed
  match transition.result with
  | .Ok advanced =>
    if advanced then
      let remaining ← state.2.2 - 1#usize
      ok (.cont (transition.sum, transition.work, remaining))
    else ok (.done (transition.sum, transition.work, transition.result))
  | .Err _ => ok (.done (transition.sum, transition.work, transition.result))

/-- This equality is against the actual generated loop body, without replacing
its owner read, arithmetic, guard, mutation or return branches. -/
theorem body_factorization (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) :
    NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.advance_rows_loop.body
      prepared stage cancellation state.1 state.2.1 state.2.2 = (do
      if state.2.2 > 0#usize then
        let finished ← Core.complete state.1
        if finished then ok (.done (state.1, state.2.1, .Ok false))
        else do
          let observed ← poll cancellation
          afterObservation prepared stage state observed
      else ok (.done (state.1, state.2.1, .Ok false))) := rfl

/-- Absence of a handle forces false. A live handle can yield either Boolean
on each poll, independently of all prior polls and its value-model snapshot. -/
def Allowed (cancellation : Cancellation) (observed : Bool) : Prop :=
  match cancellation with | none => observed = false | some _ => True

/-- One actual source continuation, with only the poll treated as an external
observation relation. Idle and completed states have no observation event. -/
inductive Iteration (prepared : Prepared) (stage : Usize) (cancellation : Cancellation) :
    State → List Bool → Flow → Prop
  | idle (state : State) (zero : state.2.2 = 0#usize) :
      Iteration prepared stage cancellation state [] (.done (state.1, state.2.1, .Ok false))
  | complete (state : State) (active : 0 < state.2.2.val)
      (finished : Core.complete state.1 = ok true) :
      Iteration prepared stage cancellation state [] (.done (state.1, state.2.1, .Ok false))
  | observed (state : State) (active : 0 < state.2.2.val)
      (unfinished : Core.complete state.1 = ok false) (value : Bool)
      (allowed : Allowed cancellation value) (flow : Flow)
      (actual : afterObservation prepared stage state value = ok flow) :
      Iteration prepared stage cancellation state [value] flow

/-- Specializing an observation to the single-poll adapter recovers the exact
emitted body. The trace invariant below does not require this specialization. -/
theorem iteration_model (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (events : List Bool) (flow : Flow)
    (iteration : Iteration prepared stage cancellation state events flow)
    (observations : ∀ value ∈ events, poll cancellation = ok value) :
    NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.advance_rows_loop.body
      prepared stage cancellation state.1 state.2.1 state.2.2 = ok flow := by
  rw [body_factorization]
  cases iteration with
  | idle zero => simp only [zero, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
  | complete active finished =>
    have positive : state.2.2 > 0#usize := by scalar_tac
    simp only [if_pos positive, finished, bind_tc_ok, ↓reduceIte]
  | observed active unfinished value _ _ actual =>
    have positive : state.2.2 > 0#usize := by scalar_tac
    simp only [if_pos positive, unfinished, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      observations value (by simp), actual]

def FlowMeaning (prepared : Prepared) (stage : Usize) (state : State) (flow : Flow) : Prop :=
  match flow with
  | .cont (next, work, remaining) => OwnerPrefix prepared stage next ∧ work.val + 1 = state.2.1.val ∧
      next.count.val = state.1.count.val + 1 ∧ remaining.val + 1 = state.2.2.val
  | .done (next, work, _) => OwnerPrefix prepared stage next ∧ work.val ≤ state.2.1.val ∧
      next.count = state.1.count

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β) (returned : β)
    (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

/-- The actual continuation preserves the owner invariant for either Boolean,
including a cancellation observation after earlier successful rows. -/
theorem continuation_preserves (prepared : Prepared) (stage : Usize) (state : State) (value : Bool)
    (flow : Flow) (prior : OwnerPrefix prepared stage state.1) (active : 0 < state.2.2.val)
    (actual : afterObservation prepared stage state value = ok flow) :
    FlowMeaning prepared stage state flow := by
  unfold afterObservation at actual
  obtain ⟨transition, stepped, rest⟩ := bind_success _ _ _ actual
  obtain ⟨valid, below, _, _, _, advanced, retained⟩ :=
    step_preserves prepared stage state.1 state.2.1 value transition prior stepped
  cases result : transition.result with
  | Err error =>
    simp only [result] at rest
    cases rest
    have same : transition.sum = state.1 := retained (by simp [result])
    exact ⟨valid, below, by rw [same]⟩
  | Ok progress =>
    cases progress with
    | false =>
      simp only [result, Bool.false_eq_true, ↓reduceIte] at rest
      cases rest
      have same : transition.sum = state.1 := retained (by simp [result])
      exact ⟨valid, below, by rw [same]⟩
    | true =>
      simp only [result, ↓reduceIte] at rest
      obtain ⟨remaining, counted, count_value⟩ := spec_imp_exists
        (Usize.sub_spec (x := state.2.2) (y := 1#usize) (by scalar_tac))
      rw [counted, bind_tc_ok] at rest
      cases rest
      exact ⟨valid, (advanced result).2, (advanced result).1, by scalar_tac⟩

theorem iteration_preserves (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (events : List Bool) (flow : Flow)
    (iteration : Iteration prepared stage cancellation state events flow)
    (prior : OwnerPrefix prepared stage state.1) : FlowMeaning prepared stage state flow := by
  cases iteration with
  | idle => exact ⟨prior, le_rfl, rfl⟩
  | complete => exact ⟨prior, le_rfl, rfl⟩
  | observed active _ value _ _ actual =>
    exact continuation_preserves prepared stage state value _ prior active actual

/-- Operational finite execution of this concrete source loop. Each edge is
an actual generated continuation, not a supplied row or residual witness. -/
inductive Run (prepared : Prepared) (stage : Usize) (cancellation : Cancellation) :
    State → List Bool → Returned → Prop
  | done {state : State} {events : List Bool} {returned : Returned}
      (iteration : Iteration prepared stage cancellation state events (.done returned)) :
      Run prepared stage cancellation state events returned
  | cont {state next : State} {events rest : List Bool} {returned : Returned}
      (iteration : Iteration prepared stage cancellation state events (.cont next))
      (later : Run prepared stage cancellation next rest returned) :
      Run prepared stage cancellation state (events ++ rest) returned

/-- Every finite observation trace preserves the initialized owner invariant,
retains spent work, and appends at most the actual initial row quota. -/
theorem run_preserves (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (events : List Bool) (returned : Returned)
    (run : Run prepared stage cancellation state events returned)
    (prior : OwnerPrefix prepared stage state.1) :
    OwnerPrefix prepared stage returned.1 ∧ returned.2.1.val ≤ state.2.1.val ∧
      state.1.count.val ≤ returned.1.count.val ∧
      returned.1.count.val ≤ state.1.count.val + state.2.2.val := by
  revert prior
  induction run with
  | @done state events returned iteration =>
    intro prior
    obtain ⟨valid, below, count⟩ := iteration_preserves prepared stage cancellation _ _ _ iteration prior
    exact ⟨valid, below, by rw [count], by rw [count]; omega⟩
  | @cont state next events rest returned iteration _ induction =>
    intro prior
    obtain ⟨valid, below, count, quota⟩ := iteration_preserves prepared stage cancellation _ _ _ iteration prior
    obtain ⟨final_valid, final_below, final_count, final_quota⟩ := induction valid
    have step_below : next.2.1.val ≤ state.2.1.val := (Nat.le_succ _).trans_eq below
    refine ⟨final_valid, final_below.trans step_below, ?_, ?_⟩
    · calc
        state.1.count.val ≤ state.1.count.val + 1 := Nat.le_succ _
        _ = next.1.count.val := count.symm
        _ ≤ returned.1.count.val := final_count
    · calc
        returned.1.count.val ≤ next.1.count.val + next.2.2.val := final_quota
        _ = state.1.count.val + state.2.2.val := by
          rw [count, Nat.add_assoc, Nat.add_comm 1 next.2.2.val, quota]

/-- Initialization is established by the actual owner admission call. The
execution premise concerns only native external observations and source control
flow; it never supplies row data or a residual equation. -/
theorem initialized_run (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64) (quota : Usize)
    (cancellation : Cancellation) (events : List Bool) (returned : Returned)
    (started : Core.begin prepared stage = ok (.Ok sum))
    (run : Run prepared stage cancellation (sum, work, quota) events returned) :
    OwnerPrefix prepared stage returned.1 ∧ returned.2.1.val ≤ work.val ∧
      returned.1.count.val ≤ quota.val := by
  have initial := initialized prepared stage sum started
  have zero := begin_spec prepared stage
  rw [started, spec_ok] at zero
  have complete := run_preserves prepared stage cancellation (sum, work, quota) events returned run initial
  refine ⟨complete.1, complete.2.1, ?_⟩
  simpa only [zero.2, show (0#u64 : U64).val = 0 from rfl, Nat.zero_add] using complete.2.2.2

private theorem poll_total (cancellation : Cancellation) :
    ∃ value, poll cancellation = ok value ∧ Allowed cancellation value := by
  cases cancellation with
  | none => exact ⟨false, rfl, rfl⟩
  | some handle => exact ⟨handle, rfl, trivial⟩

/-- Every ordinary emitted-body result has the operational interpretation.
This is a specialization of the external-observation relation, not a claim
that native concurrent observations remain fixed across iterations. -/
theorem body_iteration (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (flow : Flow)
    (actual : NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.advance_rows_loop.body
      prepared stage cancellation state.1 state.2.1 state.2.2 = ok flow) :
    ∃ events, Iteration prepared stage cancellation state events flow := by
  rw [body_factorization] at actual
  by_cases active : state.2.2 > 0#usize
  · rw [if_pos active] at actual
    have positive : 0 < state.2.2.val := by scalar_tac
    by_cases full : state.1.count = state.1.limit
    · have finished : Core.complete state.1 = ok true := by rw [complete_call, decide_eq_true full]
      rw [finished, bind_tc_ok] at actual
      simp only [↓reduceIte] at actual
      cases actual
      exact ⟨[], Iteration.complete state positive finished⟩
    · have unfinished : Core.complete state.1 = ok false := by rw [complete_call, decide_eq_false full]
      obtain ⟨value, observed, allowed⟩ := poll_total cancellation
      rw [unfinished, bind_tc_ok] at actual
      simp only [Bool.false_eq_true, ↓reduceIte, observed, bind_tc_ok] at actual
      exact ⟨[value], Iteration.observed state positive unfinished value allowed flow actual⟩
  · rw [if_neg active] at actual
    cases actual
    have zero : state.2.2 = 0#usize := by scalar_tac
    exact ⟨[], Iteration.idle state zero⟩

abbrev sourceBody (prepared : Prepared) (stage : Usize) (cancellation : Cancellation) : State → Result Flow :=
  fun state => NavierChannel3SquaresSource.cartesian.channel3.transport.accuracy.squares.advance_rows_loop.body
    prepared stage cancellation state.1 state.2.1 state.2.2

/-- Recover a finite source trace from an actual ordinary loop return. The
proof uses its strictly decreasing native quota, without a supplied history. -/
theorem loop_trace (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (returned : Returned) (prior : OwnerPrefix prepared stage state.1)
    (actual : loop (sourceBody prepared stage cancellation) state = ok returned) :
    ∃ events, Run prepared stage cancellation state events returned := by
  have bounded : ∀ fuel : Nat, ∀ current : State, current.2.2.val = fuel →
      OwnerPrefix prepared stage current.1 → ∀ output : Returned,
      loop (sourceBody prepared stage cancellation) current = ok output →
      ∃ events, Run prepared stage cancellation current events output := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel induction =>
      intro current measure valid output call
      rw [loop] at call
      cases body_call : sourceBody prepared stage cancellation current with
      | fail error => simp only [body_call] at call; cases call
      | div => simp only [body_call] at call; cases call
      | ok flow =>
        rw [body_call] at call
        obtain ⟨events, iteration⟩ := body_iteration prepared stage cancellation current flow body_call
        cases flow with
        | done result =>
          simp only [] at call
          cases call
          exact ⟨events, Run.done iteration⟩
        | cont next =>
          simp only [] at call
          obtain ⟨next_valid, _, _, quota⟩ := iteration_preserves prepared stage cancellation _ _ _ iteration valid
          have less : next.2.2.val < fuel := by
            calc
              _ < next.2.2.val + 1 := Nat.lt_succ_self _
              _ = current.2.2.val := quota
              _ = fuel := measure
          obtain ⟨later, trace⟩ := induction next.2.2.val less next rfl next_valid output call
          exact ⟨events ++ later, Run.cont iteration trace⟩
  exact bounded state.2.2.val state rfl prior returned actual

theorem advance_trace (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64) (quota : Usize)
    (cancellation : Cancellation) (returned : Core.Transition3) (prior : OwnerPrefix prepared stage sum)
    (actual : Core.advance_rows prepared stage sum work quota cancellation = ok returned) :
    ∃ events, Run prepared stage cancellation (sum, work, quota) events
      (returned.sum, returned.work, returned.result) := by
  unfold Core.advance_rows at actual
  obtain ⟨result, ran, restored⟩ := bind_success _ _ _ actual
  rcases result with ⟨next, next_work, result⟩
  cases restored
  exact loop_trace prepared stage cancellation (sum, work, quota) (next, next_work, result) prior ran

/-- The actual owned runtime loop preserves its owner-specific prefix on every
ordinary outcome. The all-observation theorem `run_preserves` separately covers
changing native flags, rather than inferring that from the value adapter. -/
theorem advance_preserves (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64) (quota : Usize)
    (cancellation : Cancellation) (returned : Core.Transition3) (prior : OwnerPrefix prepared stage sum)
    (actual : Core.advance_rows prepared stage sum work quota cancellation = ok returned) :
    OwnerPrefix prepared stage returned.sum ∧ returned.work.val ≤ work.val ∧
      sum.count.val ≤ returned.sum.count.val ∧ returned.sum.count.val ≤ sum.count.val + quota.val := by
  obtain ⟨events, run⟩ := advance_trace prepared stage sum work quota cancellation returned prior actual
  exact run_preserves prepared stage cancellation (sum, work, quota) _ _ run prior

/-- Each appended row consumes one credit. A failed started row may consume an
additional credit, so this potential can decrease but cannot increase. -/
theorem run_charged (prepared : Prepared) (stage : Usize) (cancellation : Cancellation)
    (state : State) (events : List Bool) (returned : Returned)
    (run : Run prepared stage cancellation state events returned)
    (prior : OwnerPrefix prepared stage state.1) :
    returned.2.1.val + returned.1.count.val ≤ state.2.1.val + state.1.count.val := by
  revert prior
  induction run with
  | @done state events returned iteration =>
    intro prior
    obtain ⟨_, below, count⟩ := iteration_preserves prepared stage cancellation _ _ _ iteration prior
    rw [count]
    exact Nat.add_le_add_right below _
  | @cont state next events rest returned iteration _ induction =>
    intro prior
    obtain ⟨valid, spent, count, _⟩ := iteration_preserves prepared stage cancellation _ _ _ iteration prior
    calc
      _ ≤ next.2.1.val + next.1.count.val := induction valid
      _ = next.2.1.val + (state.1.count.val + 1) := by rw [count]
      _ = (next.2.1.val + 1) + state.1.count.val := by omega
      _ = state.2.1.val + state.1.count.val := by rw [spent]

theorem advance_charged (prepared : Prepared) (stage : Usize) (sum : Sum) (work : U64) (quota : Usize)
    (cancellation : Cancellation) (returned : Core.Transition3) (prior : OwnerPrefix prepared stage sum)
    (actual : Core.advance_rows prepared stage sum work quota cancellation = ok returned) :
    returned.work.val + returned.sum.count.val ≤ work.val + sum.count.val := by
  obtain ⟨events, run⟩ := advance_trace prepared stage sum work quota cancellation returned prior actual
  exact run_charged prepared stage cancellation (sum, work, quota) _ _ run prior

end
end Navier.Channel3.Certificate.SourceSquaresTrace
