import Navier.FreeSurfaceResponseResidualSource.Funs

/-! Finite observation traces of the emitted budget and assessment lifecycle.
Only a live handle creates an atomic-load event. The value model supplies a
snapshot specialization; native execution to observations remains external. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.CancellationTrace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev State := free_surface.response.residual.State
abbrev Budget := free_surface.response.Budget
abbrev Receipt := free_surface.response.Receipt
abbrev Assessment := free_surface.response.residual.ResidualAssessment
abbrev Cancellation := free_surface.response.Cancellation
abbrev Terminal := free_surface.response.residual.ResidualTerminal
abbrev Stage := free_surface.response.residual.ResidualStage
abbrev Failure := free_surface.response.BudgetCoreFailure
abbrev Status := core.result.Result Unit free_surface.response.residual.ResidualRefusal
abbrev StepStatus := core.result.Result Unit Terminal
abbrev ChargeStatus := core.result.Result Unit Failure
abbrev Cursor := State × Budget × Usize
abbrev Returned := Status × State × Budget
abbrev PublicReturned := Status × Assessment × Budget
abbrev Flow := ControlFlow Cursor Returned

def poll (cancellation : Option Cancellation) : Result Bool :=
  match cancellation with
  | none => ok false
  | some handle => free_surface.response.Cancellation.is_cancelled handle

def chargeStatus (observed : Bool) : ChargeStatus :=
  if observed then .Err .Cancelled else .Ok ()

def debited (budget : Budget) (remaining : U64) : Budget :=
  { budget with remaining := remaining }

theorem charge_factorization (budget : Budget) (operations : U64) :
    free_surface.response.Budget.charge_core budget operations = (do
      if operations > budget.remaining then ok (.Err .Work, budget)
      else
        let remaining ← budget.remaining - operations
        let observed ← poll budget.cancellation
        ok (chargeStatus observed, debited budget remaining)) := by
  cases budget with
  | mk remaining cancellation =>
    cases cancellation with
    | none => rfl
    | some handle =>
      cases handle <;>
        simp! only [free_surface.response.Budget.charge_core, poll,
          free_surface.response.Cancellation.is_cancelled,
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
          core.sync.atomic.AtomicBoolAlign1U8.load, bind_tc_ok, chargeStatus, debited,
          Bool.false_eq_true, ↓reduceIte]

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β)
    (returned : β) (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

private theorem debit_value (budget : Budget) (operations remaining : U64)
    (fits : operations.val ≤ budget.remaining.val)
    (actual : budget.remaining - operations = ok remaining) :
    remaining.val + operations.val = budget.remaining.val := by
  have specification := U64.sub_spec (x := budget.remaining) (y := operations) fits
  rw [actual, spec_ok] at specification
  omega

/-- The only varying input is the Boolean returned by an actual Some-handle load. -/
inductive Charge (budget : Budget) (operations : U64) :
    List Bool → ChargeStatus → Budget → Prop
  | insufficient (over : budget.remaining.val < operations.val) :
      Charge budget operations [] (.Err .Work) budget
  | absent (remaining : U64) (fits : operations.val ≤ budget.remaining.val)
      (missing : budget.cancellation = none)
      (debit : budget.remaining - operations = ok remaining) :
      Charge budget operations [] (.Ok ()) (debited budget remaining)
  | observed (remaining : U64) (handle : Cancellation)
      (fits : operations.val ≤ budget.remaining.val)
      (present : budget.cancellation = some handle)
      (debit : budget.remaining - operations = ok remaining) (value : Bool) :
      Charge budget operations [value] (chargeStatus value) (debited budget remaining)

theorem charge_frame (budget : Budget) (operations : U64) (events : List Bool)
    (status : ChargeStatus) (next : Budget) (charge : Charge budget operations events status next) :
    next.cancellation = budget.cancellation ∧ next.remaining.val ≤ budget.remaining.val := by
  cases charge with
  | insufficient => exact ⟨rfl, le_rfl⟩
  | absent remaining fits _ debit =>
    have spent := debit_value budget operations remaining fits debit
    exact ⟨rfl, by dsimp only [debited]; omega⟩
  | observed remaining _ fits _ debit _ =>
    have spent := debit_value budget operations remaining fits debit
    exact ⟨rfl, by dsimp only [debited]; omega⟩

theorem charge_events (budget : Budget) (operations : U64) (events : List Bool)
    (status : ChargeStatus) (next : Budget) (charge : Charge budget operations events status next) :
    events.length ≤ 1 := by
  cases charge <;> simp

theorem charge_absent_events (budget : Budget) (operations : U64) (events : List Bool)
    (status : ChargeStatus) (next : Budget) (charge : Charge budget operations events status next)
    (missing : budget.cancellation = none) : events = [] := by
  cases charge <;> simp_all

theorem charge_cancelled (budget : Budget) (operations : U64) (events : List Bool)
    (status : ChargeStatus) (next : Budget) (charge : Charge budget operations events status next)
    (cancelled : status = .Err .Cancelled) :
    events = [true] ∧ next.remaining.val + operations.val = budget.remaining.val := by
  cases charge with
  | insufficient => cases cancelled
  | absent => cases cancelled
  | observed remaining handle fits present debit value =>
    cases value with
    | false => simp only [chargeStatus, Bool.false_eq_true, ↓reduceIte] at cancelled; cases cancelled
    | true => exact ⟨rfl, debit_value budget operations remaining fits debit⟩

/-- A zero debit still polls a supplied handle. -/
theorem charge_zero_observation (budget : Budget) (handle : Cancellation)
    (present : budget.cancellation = some handle) (value : Bool) :
    Charge budget 0#u64 [value] (chargeStatus value) budget := by
  obtain ⟨remaining, debit, specification⟩ := spec_imp_exists
    (U64.sub_spec (x := budget.remaining) (y := 0#u64) (by scalar_tac))
  have same : remaining = budget.remaining := by scalar_tac
  subst remaining
  exact Charge.observed budget.remaining handle (by change 0 ≤ budget.remaining.val; omega)
    present debit value

theorem charge_model (budget : Budget) (operations : U64) (events : List Bool)
    (status : ChargeStatus) (next : Budget) (charge : Charge budget operations events status next)
    (snapshot : ∀ value ∈ events, poll budget.cancellation = ok value) :
    free_surface.response.Budget.charge_core budget operations = ok (status, next) := by
  rw [charge_factorization]
  cases charge with
  | insufficient over =>
    have guard : operations > budget.remaining := by scalar_tac
    simp only [if_pos guard]
  | absent remaining fits missing debit =>
    have guard : ¬operations > budget.remaining := by scalar_tac
    simp only [if_neg guard, debit, bind_tc_ok, poll, missing, chargeStatus,
      Bool.false_eq_true, ↓reduceIte]
  | observed remaining handle fits present debit value =>
    have guard : ¬operations > budget.remaining := by scalar_tac
    simp only [if_neg guard, debit, bind_tc_ok, snapshot value (by simp)]

/-- Ordinary emitted returns specialize each load to its value-model snapshot. -/
theorem charge_trace (budget : Budget) (operations : U64) (status : ChargeStatus) (next : Budget)
    (actual : free_surface.response.Budget.charge_core budget operations = ok (status, next)) :
    ∃ events, Charge budget operations events status next := by
  rw [charge_factorization] at actual
  by_cases guard : operations > budget.remaining
  · rw [if_pos guard] at actual
    cases actual
    exact ⟨[], Charge.insufficient (by scalar_tac)⟩
  · rw [if_neg guard] at actual
    have fits : operations.val ≤ budget.remaining.val := by scalar_tac
    obtain ⟨remaining, debit, _⟩ := spec_imp_exists
      (U64.sub_spec (x := budget.remaining) (y := operations) fits)
    rw [debit, bind_tc_ok] at actual
    cases present : budget.cancellation with
    | none =>
      simp only [poll, present, bind_tc_ok, chargeStatus, Bool.false_eq_true, ↓reduceIte] at actual
      cases actual
      exact ⟨[], Charge.absent remaining fits present debit⟩
    | some handle =>
      have observed : poll budget.cancellation = ok handle := by
        simp only [poll, present, free_surface.response.Cancellation.is_cancelled,
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
          core.sync.atomic.AtomicBoolAlign1U8.load, bind_tc_ok]
      rw [observed, bind_tc_ok] at actual
      cases actual
      exact ⟨[handle], Charge.observed remaining handle fits present debit handle⟩

def afterCharge (receipt : Receipt) (current : Cursor) (status : ChargeStatus)
    (budget : Budget) : Result Flow := do
  match status with
  | .Ok _ =>
    let (result, next) ← free_surface.response.residual.step receipt current.1
    match result with
    | .Ok _ =>
      let visited ← current.2.2 + 1#usize
      ok (.cont (next, budget, visited))
    | .Err reason =>
      ok (.done (.Err (.Terminal reason), { next with terminal := some reason }, budget))
  | .Err failure =>
    match failure with
    | .Work => ok (.done (.Err .Budget, current.1, budget))
    | .Cancelled => ok (.done (.Err .Cancelled, current.1, budget))

theorem cancelled_continuation (receipt : Receipt) (current : Cursor) (operations : U64)
    (events : List Bool) (status : ChargeStatus) (budget : Budget)
    (charge : Charge current.2.1 operations events status budget)
    (cancelled : status = .Err .Cancelled) (flow : Flow)
    (actual : afterCharge receipt current status budget = ok flow) :
    flow = .done (.Err .Cancelled, current.1, budget) ∧ events = [true] ∧
      budget.remaining.val + operations.val = current.2.1.remaining.val := by
  obtain ⟨event, spent⟩ := charge_cancelled _ _ _ _ _ charge cancelled
  rw [cancelled] at actual
  change ok (.done (.Err .Cancelled, current.1, budget)) = ok flow at actual
  cases actual
  exact ⟨rfl, event, spent⟩

theorem body_factorization (receipt : Receipt) (quota : Usize) (current : Cursor) :
    free_surface.response.residual.advance_batches_loop.body receipt quota
      current.1 current.2.1 current.2.2 = (do
      if current.2.2 < quota then
        let active ← core.cmp.PartialEq.ne.trait_default
          free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage
          current.1.stage .Complete
        if active then
          let operations ← free_surface.response.residual.ResidualStage.cost current.1.stage
          let (status, budget) ← free_surface.response.Budget.charge_core current.2.1 operations
          afterCharge receipt current status budget
        else ok (.done (.Ok (), current.1, current.2.1))
      else ok (.done (.Ok (), current.1, current.2.1))) := by
  unfold free_surface.response.residual.advance_batches_loop.body afterCharge
  rfl

def stageActive (stage : Stage) : Bool :=
  match stage with | .Complete => false | _ => true

theorem stage_guard (stage : Stage) :
    core.cmp.PartialEq.ne.trait_default
      free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage
      stage .Complete = ok (stageActive stage) := by
  cases stage <;>
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage.eq,
      free_surface.response.residual.ResidualStage.read_discriminant, stageActive, bind_tc_ok] <;>
    congr 1 <;> scalar_tac

private theorem stage_guard_unfinished (stage : Stage) (unfinished : stage ≠ .Complete) :
    core.cmp.PartialEq.ne.trait_default
      free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage
      stage .Complete = ok true := by
  rw [stage_guard]
  cases stage <;> first | rfl | exact False.elim (unfinished rfl)

private theorem cost_total (stage : Stage) :
    ∃ operations, free_surface.response.residual.ResidualStage.cost stage = ok operations := by
  cases stage <;> exact ⟨_, rfl⟩

def chargeSteps (status : ChargeStatus) : Nat :=
  match status with | .Ok _ => 1 | .Err _ => 0

/-- Quota and Complete guards have no charge or observation edge. -/
inductive Iteration (receipt : Receipt) (quota : Usize) :
    Cursor → List Bool → Nat → Flow → Prop
  | idle (current : Cursor) (inactive : ¬current.2.2 < quota) :
      Iteration receipt quota current [] 0 (.done (.Ok (), current.1, current.2.1))
  | complete (current : Cursor) (active : current.2.2 < quota)
      (finished : current.1.stage = .Complete) :
      Iteration receipt quota current [] 0 (.done (.Ok (), current.1, current.2.1))
  | charged (current : Cursor) (active : current.2.2 < quota)
      (unfinished : current.1.stage ≠ .Complete) {operations : U64}
      (cost : free_surface.response.residual.ResidualStage.cost current.1.stage = ok operations)
      {events : List Bool} {status : ChargeStatus} {budget : Budget}
      (charge : Charge current.2.1 operations events status budget) {flow : Flow}
      (actual : afterCharge receipt current status budget = ok flow) :
      Iteration receipt quota current events (chargeSteps status) flow

theorem iteration_model (receipt : Receipt) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (flow : Flow)
    (iteration : Iteration receipt quota current events steps flow)
    (snapshot : ∀ value ∈ events, poll current.2.1.cancellation = ok value) :
    free_surface.response.residual.advance_batches_loop.body receipt quota
      current.1 current.2.1 current.2.2 = ok flow := by
  rw [body_factorization]
  cases iteration with
  | idle inactive => simp only [if_neg inactive]
  | complete active finished =>
    have guard : core.cmp.PartialEq.ne.trait_default
        free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage
        current.1.stage .Complete = ok false := by simp [stage_guard, finished, stageActive]
    simp only [if_pos active, guard, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | charged active unfinished cost charge actual =>
    have guard := stage_guard_unfinished current.1.stage unfinished
    simp! only [if_pos active, guard, bind_tc_ok, ↓reduceIte, cost,
      charge_model _ _ _ _ _ charge snapshot, actual]

def StepPreserves (receipt : Receipt) (P : State → Prop) : Prop :=
  ∀ state status next, P state →
    free_surface.response.residual.step receipt state = ok (status, next) → P next

def LatchClosed (P : State → Prop) : Prop :=
  ∀ state reason, P state → P { state with terminal := some reason }

def FlowMeaning (P : State → Prop) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (flow : Flow) : Prop :=
  match flow with
  | .cont next => P next.1 ∧ next.2.1.remaining.val ≤ current.2.1.remaining.val ∧
      next.2.1.cancellation = current.2.1.cancellation ∧ steps = 1 ∧ events.length ≤ 1 ∧
      next.2.2.val = current.2.2.val + 1 ∧ next.2.2.val ≤ quota.val
  | .done returned => P returned.2.1 ∧ returned.2.2.remaining.val ≤ current.2.1.remaining.val ∧
      returned.2.2.cancellation = current.2.1.cancellation ∧
      steps + current.2.2.val ≤ quota.val ∧ events.length + current.2.2.val ≤ quota.val

theorem continuation_preserves (receipt : Receipt) (P : State → Prop)
    (preserves : StepPreserves receipt P) (latch : LatchClosed P) (quota : Usize)
    (current : Cursor) (active : current.2.2 < quota) (prior : P current.1)
    (operations : U64) (events : List Bool) (status : ChargeStatus) (budget : Budget)
    (charge : Charge current.2.1 operations events status budget) (flow : Flow)
    (actual : afterCharge receipt current status budget = ok flow) :
    FlowMeaning P quota current events (chargeSteps status) flow := by
  obtain ⟨frame, below⟩ := charge_frame _ _ _ _ _ charge
  have events_bound := charge_events _ _ _ _ _ charge
  have room : current.2.2.val < quota.val := by scalar_tac
  unfold afterCharge at actual
  cases status with
  | Err failure =>
    cases failure <;> simp only [] at actual <;> cases actual <;>
      exact ⟨prior, below, frame, by dsimp only [chargeSteps]; omega, by omega⟩
  | Ok success =>
    obtain ⟨transition, stepped, rest⟩ := bind_success _ _ _ actual
    rcases transition with ⟨result, next⟩
    have valid := preserves current.1 result next prior stepped
    cases result with
    | Err reason =>
      cases rest
      exact ⟨latch next reason valid, below, frame, by dsimp only [chargeSteps]; omega, by omega⟩
    | Ok success =>
      change (do
        let visited ← current.2.2 + 1#usize
        ok (.cont (next, budget, visited))) = ok flow at rest
      obtain ⟨visited, advanced, value⟩ := spec_imp_exists
        (Usize.add_spec (x := current.2.2) (y := 1#usize) (by scalar_tac))
      rw [advanced, bind_tc_ok] at rest
      cases rest
      exact ⟨valid, below, frame, rfl, events_bound, by scalar_tac, by scalar_tac⟩

theorem iteration_preserves (receipt : Receipt) (P : State → Prop)
    (preserves : StepPreserves receipt P) (latch : LatchClosed P) (quota : Usize)
    (current : Cursor) (events : List Bool) (steps : Nat) (flow : Flow)
    (iteration : Iteration receipt quota current events steps flow)
    (prior : P current.1) (bounded : current.2.2.val ≤ quota.val) :
    FlowMeaning P quota current events steps flow := by
  cases iteration with
  | idle =>
    exact ⟨prior, le_rfl, rfl, by simpa only [Nat.zero_add] using bounded,
      by simpa only [List.length_nil, Nat.zero_add] using bounded⟩
  | complete =>
    exact ⟨prior, le_rfl, rfl, by simpa only [Nat.zero_add] using bounded,
      by simpa only [List.length_nil, Nat.zero_add] using bounded⟩
  | charged active _ _ charge actual =>
    exact continuation_preserves receipt P preserves latch quota current active prior _ _ _ _ charge _ actual

theorem iteration_absent_events (receipt : Receipt) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (flow : Flow)
    (iteration : Iteration receipt quota current events steps flow)
    (missing : current.2.1.cancellation = none) : events = [] := by
  cases iteration with
  | idle => rfl
  | complete => rfl
  | charged _ _ _ charge _ => exact charge_absent_events _ _ _ _ _ charge missing

theorem iteration_complete (receipt : Receipt) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (flow : Flow)
    (iteration : Iteration receipt quota current events steps flow)
    (finished : current.1.stage = .Complete) :
    events = [] ∧ steps = 0 ∧ flow = .done (.Ok (), current.1, current.2.1) := by
  cases iteration with
  | idle => exact ⟨rfl, rfl, rfl⟩
  | complete => exact ⟨rfl, rfl, rfl⟩
  | charged _ unfinished => exact False.elim (unfinished finished)

inductive Run (receipt : Receipt) (quota : Usize) :
    Cursor → List Bool → Nat → Returned → Prop
  | done {current : Cursor} {events : List Bool} {steps : Nat} {returned : Returned}
      (iteration : Iteration receipt quota current events steps (.done returned)) :
      Run receipt quota current events steps returned
  | cont {current next : Cursor} {events rest : List Bool} {steps later_steps : Nat}
      {returned : Returned}
      (iteration : Iteration receipt quota current events steps (.cont next))
      (later : Run receipt quota next rest later_steps returned) :
      Run receipt quota current (events ++ rest) (steps + later_steps) returned

/-- Independent observations preserve every instantiated source-step invariant. -/
theorem run_preserves (receipt : Receipt) (P : State → Prop)
    (preserves : StepPreserves receipt P) (latch : LatchClosed P) (quota : Usize)
    (current : Cursor) (events : List Bool) (steps : Nat) (returned : Returned)
    (run : Run receipt quota current events steps returned)
    (prior : P current.1) (bounded : current.2.2.val ≤ quota.val) :
    P returned.2.1 ∧ returned.2.2.remaining.val ≤ current.2.1.remaining.val ∧
      returned.2.2.cancellation = current.2.1.cancellation ∧
      steps + current.2.2.val ≤ quota.val ∧ events.length + current.2.2.val ≤ quota.val := by
  revert prior bounded
  induction run with
  | @done current events steps returned iteration =>
    intro prior bounded
    exact iteration_preserves receipt P preserves latch quota current events steps _ iteration prior bounded
  | @cont current next events rest steps later_steps returned iteration later induction =>
    intro prior bounded
    obtain ⟨valid, below, frame, one, event_bound, visited, within⟩ :=
      iteration_preserves receipt P preserves latch quota current events steps _ iteration prior bounded
    obtain ⟨final_valid, final_below, final_frame, final_steps, final_events⟩ := induction valid within
    refine ⟨final_valid, final_below.trans below, final_frame.trans frame, ?_, ?_⟩
    · omega
    · rw [List.length_append]
      omega

theorem run_absent_events (receipt : Receipt) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (returned : Returned)
    (run : Run receipt quota current events steps returned)
    (bounded : current.2.2.val ≤ quota.val) (missing : current.2.1.cancellation = none) :
    events = [] := by
  revert bounded missing
  induction run with
  | done iteration =>
    intro _ missing
    exact iteration_absent_events _ _ _ _ _ _ iteration missing
  | cont iteration later induction =>
    intro bounded missing
    have no_events := iteration_absent_events _ _ _ _ _ _ iteration missing
    obtain ⟨_, _, frame, _, _, _, within⟩ := iteration_preserves receipt (fun _ => True)
      (by intro _ _ _ _ _; trivial) (by intro _ _ _; trivial) _ _ _ _ _ iteration trivial bounded
    have no_later := induction within (frame.trans missing)
    simp only [no_events, no_later, List.nil_append]

theorem run_complete (receipt : Receipt) (quota : Usize) (current : Cursor)
    (events : List Bool) (steps : Nat) (returned : Returned)
    (run : Run receipt quota current events steps returned) (finished : current.1.stage = .Complete) :
    events = [] ∧ steps = 0 ∧ returned = (.Ok (), current.1, current.2.1) := by
  cases run with
  | done iteration =>
    obtain ⟨no_events, no_steps, same⟩ := iteration_complete _ _ _ _ _ _ iteration finished
    cases same
    exact ⟨no_events, no_steps, rfl⟩
  | cont iteration later =>
    obtain ⟨_, _, impossible⟩ := iteration_complete _ _ _ _ _ _ iteration finished
    cases impossible

/-- Recovering a source return uses snapshots, not changing native observations. -/
theorem body_iteration (receipt : Receipt) (quota : Usize) (current : Cursor) (flow : Flow)
    (actual : free_surface.response.residual.advance_batches_loop.body receipt quota
      current.1 current.2.1 current.2.2 = ok flow) :
    ∃ events steps, Iteration receipt quota current events steps flow := by
  classical
  rw [body_factorization] at actual
  by_cases active : current.2.2 < quota
  · by_cases finished : current.1.stage = .Complete
    · have guard : core.cmp.PartialEq.ne.trait_default
          free_surface.response.residual.ResidualStage.Insts.CoreCmpPartialEqResidualStage
          current.1.stage .Complete = ok false := by simp [stage_guard, finished, stageActive]
      simp only [if_pos active, guard, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at actual
      cases actual
      exact ⟨[], 0, Iteration.complete current active finished⟩
    · have guard := stage_guard_unfinished current.1.stage finished
      obtain ⟨operations, cost⟩ := cost_total current.1.stage
      simp only [if_pos active, guard, bind_tc_ok, ↓reduceIte, cost] at actual
      obtain ⟨charged, charge_call, rest⟩ := bind_success _ _ _ actual
      rcases charged with ⟨status, budget⟩
      obtain ⟨events, charge⟩ := charge_trace _ _ _ _ charge_call
      exact ⟨events, chargeSteps status, Iteration.charged current active finished cost charge rest⟩
  · rw [if_neg active] at actual
    cases actual
    exact ⟨[], 0, Iteration.idle current active⟩

abbrev sourceBody (receipt : Receipt) (quota : Usize) : Cursor → Result Flow :=
  fun current => free_surface.response.residual.advance_batches_loop.body receipt quota
    current.1 current.2.1 current.2.2

theorem loop_trace (receipt : Receipt) (quota : Usize) (current : Cursor) (returned : Returned)
    (bounded : current.2.2.val ≤ quota.val)
    (actual : loop (sourceBody receipt quota) current = ok returned) :
    ∃ events steps, Run receipt quota current events steps returned := by
  have finite : ∀ fuel : Nat, ∀ cursor : Cursor, quota.val-cursor.2.2.val = fuel →
      cursor.2.2.val ≤ quota.val → ∀ output : Returned,
      loop (sourceBody receipt quota) cursor = ok output →
      ∃ events steps, Run receipt quota cursor events steps output := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel induction =>
      intro cursor measure within output call
      rw [loop] at call
      cases body_call : sourceBody receipt quota cursor with
      | fail error => simp only [body_call] at call; cases call
      | div => simp only [body_call] at call; cases call
      | ok flow =>
        rw [body_call] at call
        obtain ⟨events, steps, iteration⟩ := body_iteration receipt quota cursor flow body_call
        cases flow with
        | done result =>
          simp only [] at call
          cases call
          exact ⟨events, steps, Run.done iteration⟩
        | cont next =>
          simp only [] at call
          obtain ⟨_, _, _, _, _, visited, next_within⟩ := iteration_preserves receipt (fun _ => True)
            (by intro _ _ _ _ _; trivial) (by intro _ _ _; trivial)
            quota cursor events steps _ iteration trivial within
          have less : quota.val-next.2.2.val < fuel := by omega
          obtain ⟨later, later_steps, trace⟩ := induction _ less next rfl next_within output call
          exact ⟨events ++ later, steps + later_steps, Run.cont iteration trace⟩
  exact finite _ current rfl bounded returned actual

inductive Advance (receipt : Receipt) (initial : State) (quota : Usize) (budget : Budget) :
    List Bool → Nat → Returned → Prop
  | latched (reason : Terminal) (terminal : initial.terminal = some reason) :
      Advance receipt initial quota budget [] 0 (.Err (.Terminal reason), initial, budget)
  | running (unlatched : initial.terminal = none) {events : List Bool} {steps : Nat}
      {returned : Returned} (run : Run receipt quota (initial, budget, 0#usize) events steps returned) :
      Advance receipt initial quota budget events steps returned

theorem advance_latched (receipt : Receipt) (initial : State) (quota : Usize)
    (budget : Budget) (events : List Bool) (steps : Nat) (returned : Returned)
    (advance : Advance receipt initial quota budget events steps returned)
    (reason : Terminal) (terminal : initial.terminal = some reason) :
    events = [] ∧ steps = 0 ∧ returned = (.Err (.Terminal reason), initial, budget) := by
  cases advance with
  | latched previous existing =>
    have same : previous = reason := Option.some.inj (existing.symm.trans terminal)
    subst previous
    exact ⟨rfl, rfl, rfl⟩
  | running unlatched => rw [terminal] at unlatched; cases unlatched

theorem advance_preserves (receipt : Receipt) (P : State → Prop)
    (preserves : StepPreserves receipt P) (latch : LatchClosed P) (initial : State)
    (quota : Usize) (budget : Budget) (events : List Bool) (steps : Nat) (returned : Returned)
    (advance : Advance receipt initial quota budget events steps returned) (prior : P initial) :
    P returned.2.1 ∧ returned.2.2.remaining.val ≤ budget.remaining.val ∧
      returned.2.2.cancellation = budget.cancellation ∧ steps ≤ quota.val ∧ events.length ≤ quota.val := by
  cases advance with
  | latched => exact ⟨prior, le_rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
  | running _ run =>
    simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero] using
      run_preserves receipt P preserves latch quota (initial, budget, 0#usize)
        events steps returned run prior (by scalar_tac)

theorem advance_absent_events (receipt : Receipt) (initial : State) (quota : Usize)
    (budget : Budget) (events : List Bool) (steps : Nat) (returned : Returned)
    (advance : Advance receipt initial quota budget events steps returned)
    (missing : budget.cancellation = none) : events = [] := by
  cases advance with
  | latched => rfl
  | running _ run => exact run_absent_events _ _ _ _ _ _ run (by scalar_tac) missing

theorem advance_zero_events (receipt : Receipt) (initial : State) (budget : Budget)
    (events : List Bool) (steps : Nat) (returned : Returned)
    (advance : Advance receipt initial 0#usize budget events steps returned) :
    events = [] ∧ steps = 0 := by
  obtain ⟨_, _, _, step_bound, event_bound⟩ := advance_preserves receipt (fun _ => True)
    (by intro _ _ _ _ _; trivial) (by intro _ _ _; trivial) _ _ _ _ _ _ advance trivial
  have zero : (0#usize : Usize).val = 0 := rfl
  rw [zero] at step_bound event_bound
  exact ⟨List.length_eq_zero_iff.mp (by omega), by omega⟩

theorem advance_complete (receipt : Receipt) (initial : State) (quota : Usize)
    (budget : Budget) (events : List Bool) (steps : Nat) (returned : Returned)
    (advance : Advance receipt initial quota budget events steps returned)
    (finished : initial.stage = .Complete) :
    events = [] ∧ steps = 0 ∧ returned.2.1 = initial ∧ returned.2.2 = budget := by
  cases advance with
  | latched => exact ⟨rfl, rfl, rfl, rfl⟩
  | running _ run =>
    obtain ⟨no_events, no_steps, same⟩ := run_complete _ _ _ _ _ _ run finished
    rw [same]
    exact ⟨no_events, no_steps, rfl, rfl⟩

theorem advance_trace (receipt : Receipt) (initial : State) (quota : Usize)
    (budget : Budget) (returned : Returned)
    (actual : free_surface.response.residual.advance_batches receipt initial quota budget = ok returned) :
    ∃ events steps, Advance receipt initial quota budget events steps returned := by
  unfold free_surface.response.residual.advance_batches at actual
  cases terminal : initial.terminal with
  | some reason =>
    rw [terminal] at actual
    cases actual
    exact ⟨[], 0, Advance.latched reason terminal⟩
  | none =>
    rw [terminal] at actual
    change loop (sourceBody receipt quota) (initial, budget, 0#usize) = ok returned at actual
    obtain ⟨events, steps, run⟩ := loop_trace receipt quota _ returned (by scalar_tac) actual
    exact ⟨events, steps, Advance.running terminal run⟩

inductive PublicRun (self : Assessment) (quota : Usize) (budget : Budget) :
    List Bool → Nat → PublicReturned → Prop
  | returned {events : List Bool} {steps : Nat} {status : Status} {state : State} {next : Budget}
      (advance : Advance self.receipt self.state quota budget events steps (status, state, next)) :
      PublicRun self quota budget events steps (status, { self with state := state }, next)

theorem public_run_preserves (self : Assessment) (P : State → Prop)
    (preserves : StepPreserves self.receipt P) (latch : LatchClosed P) (quota : Usize)
    (budget : Budget) (events : List Bool) (steps : Nat) (returned : PublicReturned)
    (run : PublicRun self quota budget events steps returned) (prior : P self.state) :
    P returned.2.1.state ∧ returned.2.1.receipt = self.receipt ∧
      returned.2.2.remaining.val ≤ budget.remaining.val ∧ returned.2.2.cancellation = budget.cancellation ∧
      steps ≤ quota.val ∧ events.length ≤ quota.val := by
  cases run with
  | returned advance =>
    obtain ⟨valid, below, frame, step_bound, event_bound⟩ :=
      advance_preserves self.receipt P preserves latch self.state quota budget _ _ _ advance prior
    exact ⟨valid, rfl, below, frame, step_bound, event_bound⟩

theorem public_factorization (self : Assessment) (quota : Usize) (budget : Budget) :
    free_surface.response.residual.ResidualAssessment.advance self quota budget = (do
      let (status, state, next) ←
        free_surface.response.residual.advance_batches self.receipt self.state quota budget
      ok (status, { self with state := state }, next)) := rfl

theorem public_advance_trace (self : Assessment) (quota : Usize) (budget : Budget)
    (returned : PublicReturned)
    (actual : free_surface.response.residual.ResidualAssessment.advance self quota budget = ok returned) :
    ∃ events steps, PublicRun self quota budget events steps returned := by
  rw [public_factorization] at actual
  obtain ⟨raw, called, rest⟩ := bind_success _ _ _ actual
  rcases raw with ⟨status, state, next⟩
  cases rest
  obtain ⟨events, steps, advance⟩ := advance_trace self.receipt self.state quota budget _ called
  exact ⟨events, steps, PublicRun.returned advance⟩

theorem public_receipt_frame (self : Assessment) (quota : Usize) (budget : Budget)
    (returned : PublicReturned)
    (actual : free_surface.response.residual.ResidualAssessment.advance self quota budget = ok returned) :
    returned.2.1.receipt = self.receipt := by
  rw [public_factorization] at actual
  obtain ⟨raw, _, rest⟩ := bind_success _ _ _ actual
  rcases raw with ⟨status, state, next⟩
  cases rest
  rfl

end
end Navier.FreeSurfaceResponseResidualSource.CancellationTrace
