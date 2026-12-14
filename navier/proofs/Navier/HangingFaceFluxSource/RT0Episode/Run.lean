import Navier.HangingFaceFluxSource.RT0Episode.Cycle

/-! Runs of the native episode API from one successful start, and the lineage invariant
they keep.

`Next` is one `ok` return of a public call on an owner: `step_rt0_episode` advanced, refused
for any reason, or fired; `narrow_rt0_guard` accepted or refused; `close_rt0_event` closed or
refused; `reopen_rt0_episode` opened or refused. A refused close or reopen continues with the
owner in the refusal's public field. `Reach origin released phase` is a successful
`start_rt0_episode origin` followed by finitely many `Next` steps, and `released` is the sum
of the stocks of the windows closed on the way. A refused start returns no owner and is not
a state. The relation does not model a caller dropping an owner, read-only accessors, or a
call that does not return `ok`. `Reach.step_returns`, `Reach.narrow_returns`,
`Reach.close_returns` and `Reach.reopen_returns` show that each call on a reachable owner
returns `ok` with a reachable owner.

`Reach.good` gives, for any number of cycles: the window input of a live or fired phase and
a closed cut carry the origin's parents and work limit, their two amounts are the origin's
plus `released`, a live or fired cut also holds its own window's stock, and the clock is below
the spent work. `Counted` also counts one credit for the start and the `cost` of each step;
the count plus the remaining work is the origin's work limit (`Counted.ledger`). -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

set_option autoImplicit false

/-- Where a run stands: inside a window, on a fired cut, or on the coarse cut between windows.
In a run, `input` is the start input or the input that reopen synthesizes. -/
inductive Phase where
  | live (input : episode.Rt0EpisodeInput) (live : episode.Rt0Episode)
  | fired (input : episode.Rt0EpisodeInput) (event : episode.Rt0Event)
  | closed (closed : episode.Rt0Closed)

/-- The work ledger an owner in this phase carries. -/
def Phase.work : Phase → episode.Rt0Work
  | .live _ e => e.state.work
  | .fired _ ev => ev.state.work
  | .closed c => c.work

/-- The clock an owner in this phase carries. -/
def Phase.tick : Phase → U32
  | .live _ e => e.state.cut.tick
  | .fired _ ev => ev.state.cut.tick
  | .closed c => c.tick

/-- Credits charged to a refused step: none for `WorkExhausted`, one otherwise. -/
def stepCost : episode.Rt0StepRefusal → ℕ
  | .WorkExhausted => 0
  | _ => 1

/-- Credits charged to a refused close: none for `WorkExhausted`, one otherwise. -/
def closeCost : episode.Rt0CloseError → ℕ
  | .WorkExhausted => 0
  | .AmountRange => 1

/-- Credits charged to a refused reopen: none for `WorkExhausted`, one otherwise. -/
def reopenCost : episode.Rt0StartError → ℕ
  | .WorkExhausted => 0
  | _ => 1

/-- One `ok` return of a public call on an owner. `cost` is read from the return: one for an
advance, a fire, a successful close and a successful reopen, none for a guard check, and the
charge of its reason for a refused step, close or reopen. Only a successful close changes
`released`, by its window's stock. -/
inductive Next : ℕ × Phase → ℕ → ℕ × Phase → Prop
  | advance {released : ℕ} {input : episode.Rt0EpisodeInput} {live next : episode.Rt0Episode}
      (returned : episode.step_rt0_episode live = ok (.Advanced next)) :
      Next (released, .live input live) 1 (released, .live input next)
  | stepRefused {released : ℕ} {input : episode.Rt0EpisodeInput}
      {live restart : episode.Rt0Episode} {reason : episode.Rt0StepRefusal}
      (returned : episode.step_rt0_episode live = ok (.Refused restart reason)) :
      Next (released, .live input live) (stepCost reason) (released, .live input restart)
  | narrowed {released : ℕ} {input : episode.Rt0EpisodeInput} {live next : episode.Rt0Episode}
      {evidence : episode.Rt0GuardEvidence}
      (returned : episode.narrow_rt0_guard live evidence = ok (.Ok (), next)) :
      Next (released, .live input live) 0 (released, .live input next)
  | narrowRefused {released : ℕ} {input : episode.Rt0EpisodeInput}
      {live next : episode.Rt0Episode} {evidence : episode.Rt0GuardEvidence}
      {reason : episode.Rt0GuardRefusal}
      (returned : episode.narrow_rt0_guard live evidence = ok (.Err reason, next)) :
      Next (released, .live input live) 0 (released, .live input next)
  | fire {released : ℕ} {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
      {event : episode.Rt0Event}
      (returned : episode.step_rt0_episode live = ok (.Fired event)) :
      Next (released, .live input live) 1 (released, .fired input event)
  | closeRefused {released : ℕ} {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
      {refusal : episode.Rt0CloseRefusal}
      (returned : episode.close_rt0_event event = ok (.Err refusal)) :
      Next (released, .fired input event) (closeCost refusal.reason)
        (released, .fired input refusal.event)
  | close {released : ℕ} {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
      {closed : episode.Rt0Closed}
      (returned : episode.close_rt0_event event = ok (.Ok closed)) :
      Next (released, .fired input event) 1 (released + input.stock.val, .closed closed)
  | reopenRefused {released : ℕ} {closed : episode.Rt0Closed} {window : episode.Rt0Window}
      {refusal : episode.Rt0ReopenRefusal}
      (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
      Next (released, .closed closed) (reopenCost refusal.reason) (released, .closed refusal.closed)
  | reopen {released : ℕ} {closed : episode.Rt0Closed} {window : episode.Rt0Window}
      {live : episode.Rt0Episode}
      (returned : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
      Next (released, .closed closed) 1 (released, .live (reopenInput closed window) live)

/-- Some `Next` step leads from one pair to the other. -/
def Step (before after : ℕ × Phase) : Prop := ∃ cost, Next before cost after

/-- Reachability from a successful start on `origin` by `Next` steps. -/
inductive Reach (origin : episode.Rt0EpisodeInput) : ℕ → Phase → Prop
  | start {live : episode.Rt0Episode}
      (returned : episode.start_rt0_episode origin = ok (.Ok live)) :
      Reach origin 0 (.live origin live)
  | next {released released' cost : ℕ} {phase phase' : Phase}
      (prior : Reach origin released phase)
      (step : Next (released, phase) cost (released', phase')) :
      Reach origin released' phase'

/-- `Reach` with `paid`: one for the start plus the `cost` of each `Next` step. -/
inductive Counted (origin : episode.Rt0EpisodeInput) : ℕ → ℕ → Phase → Prop
  | start {live : episode.Rt0Episode}
      (returned : episode.start_rt0_episode origin = ok (.Ok live)) :
      Counted origin 1 0 (.live origin live)
  | next {paid released released' cost : ℕ} {phase phase' : Phase}
      (prior : Counted origin paid released phase)
      (step : Next (released, phase) cost (released', phase')) :
      Counted origin (paid + cost) released' phase'

/-- The invariant of each phase. -/
def Phase.Good (origin : episode.Rt0EpisodeInput) (released : ℕ) : Phase → Prop
  | .live input e => Chained origin released input ∧ Live input e
  | .fired input ev => Chained origin released input ∧ Released input ev
  | .closed c => Between origin released c

/-- A refused close returns an event that is released for the same window input. -/
theorem released_of_close_refused {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {refusal : episode.Rt0CloseRefusal} (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Err refusal)) :
    Released input refusal.event := by
  obtain ⟨shape, cases⟩ := close_refused returned
  rcases cases with ⟨_, same⟩ | ⟨_, paid, _⟩
  · rw [same]
    exact h
  · rw [shape]
    refine ⟨h.request, h.checked, h.guard, h.threshold, h.inBand, h.limit, h.empty, ?_,
      h.conserved⟩
    have prior := h.tickPaid
    change event.state.cut.tick.val <
      event.state.work.limit.val - refusal.event.state.work.remaining.val
    omega

/-- Each `Next` step keeps the invariant, with `released` grown as the step says. -/
theorem Next.good {origin : episode.Rt0EpisodeInput} {released released' cost : ℕ}
    {phase phase' : Phase} (good : phase.Good origin released)
    (step : Next (released, phase) cost (released', phase')) : phase'.Good origin released' := by
  cases step with
  | advance returned =>
    obtain ⟨c, h⟩ := good
    have spec := linked_step h
    simp only [returned, WP.spec_ok] at spec
    exact ⟨c, spec.2⟩
  | stepRefused returned =>
    obtain ⟨c, h⟩ := good
    have spec := linked_step h
    simp only [returned, WP.spec_ok] at spec
    exact ⟨c, spec.2⟩
  | narrowed returned => exact ⟨good.1, live_after_narrow good.2 returned⟩
  | narrowRefused returned =>
    rw [narrow_refused_owner returned]
    exact good
  | fire returned => exact ⟨good.1, released_of_fired good.2 returned⟩
  | closeRefused returned => exact ⟨good.1, released_of_close_refused good.2 returned⟩
  | close returned => exact close_between good.1 good.2 returned
  | reopenRefused returned => exact reopen_refused_between good returned
  | reopen returned => exact reopen_chained good returned

/-- Every reachable phase satisfies its invariant. -/
theorem Reach.good {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) : phase.Good origin released := by
  induction reach with
  | start returned => exact ⟨chained_origin origin, live_of_start returned⟩
  | next _ step ih => exact Next.good ih step

/-- A reachable live owner is live for its window input, so `advanced_threshold_absence`,
`fired_threshold_contact` and the other theorems on `Live` apply to it. -/
theorem Reach.live {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) : Live input live :=
  reach.good.2

/-- A phase reached by `Step`s from a reachable one is reachable. -/
theorem Reach.steps {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    {after : ℕ × Phase} (reach : Reach origin released phase)
    (run : Relation.ReflTransGen Step (released, phase) after) : Reach origin after.1 after.2 := by
  induction run with
  | refl => exact reach
  | tail _ step ih =>
    obtain ⟨_, step⟩ := step
    exact ih.next step

/-! Each public call on a reachable owner returns `ok` with a reachable owner. -/

/-- A step on a reachable live owner returns, and each returned owner is reachable. -/
theorem Reach.step_returns {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) :
    ∃ progress, episode.step_rt0_episode live = ok progress ∧ match progress with
      | .Advanced owner => Reach origin released (.live input owner)
      | .Refused restart _ => Reach origin released (.live input restart)
      | .Fired fired => Reach origin released (.fired input fired) := by
  obtain ⟨progress, returned, _⟩ := spec_imp_exists (step_spec live reach.live.tick_bound)
  refine ⟨progress, returned, ?_⟩
  cases progress with
  | Advanced _ => exact reach.next (.advance returned)
  | Refused _ _ => exact reach.next (.stepRefused returned)
  | Fired _ => exact reach.next (.fire returned)

/-- A guard check on a reachable live owner returns, with any evidence, and the returned
owner is reachable. -/
theorem Reach.narrow_returns {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) (evidence : episode.Rt0GuardEvidence) :
    ∃ result next, episode.narrow_rt0_guard live evidence = ok (result, next) ∧
      Reach origin released (.live input next) := by
  obtain ⟨⟨result, next⟩, returned, _⟩ := spec_imp_exists (narrow_guard_spec live evidence)
  refine ⟨result, next, returned, ?_⟩
  cases result with
  | Ok u =>
    cases u
    exact reach.next (.narrowed returned)
  | Err _ => exact reach.next (.narrowRefused returned)

/-- A close of a reachable fired event returns. A closed cut is reachable with the window's
stock added to `released`, and a refusal's event is reachable. -/
theorem Reach.close_returns {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    (reach : Reach origin released (.fired input event)) :
    ∃ result, episode.close_rt0_event event = ok result ∧ match result with
      | .Ok cut => Reach origin (released + input.stock.val) (.closed cut)
      | .Err refusal => Reach origin released (.fired input refusal.event) := by
  obtain ⟨result, returned, _⟩ := spec_imp_exists (close_spec event)
  refine ⟨result, returned, ?_⟩
  cases result with
  | Ok _ => exact reach.next (.close returned)
  | Err _ => exact reach.next (.closeRefused returned)

/-- A reopen of a reachable closed cut returns, with any window, and the returned owner is
reachable. -/
theorem Reach.reopen_returns {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed))
    (window : episode.Rt0Window) :
    ∃ result, episode.reopen_rt0_episode closed window = ok result ∧ match result with
      | .Ok owner => Reach origin released (.live (reopenInput closed window) owner)
      | .Err refusal => Reach origin released (.closed refusal.closed) := by
  obtain ⟨result, returned, _⟩ := spec_imp_exists (reopen_spec closed window)
  refine ⟨result, returned, ?_⟩
  cases result with
  | Ok _ => exact reach.next (.reopen returned)
  | Err _ => exact reach.next (.reopenRefused returned)

/-! Inventory, parents and clock. -/

/-- Inventory of any reachable live cut, after any number of cycles: the origin's two amounts,
all stock released by closed windows, and the current window's stock. -/
theorem Reach.live_inventory {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) :
    inventory live.state.cut =
      origin.west_amount.val + origin.east_amount.val + released + input.stock.val :=
  reach.good.1.inventory reach.good.2

/-- A reachable fired cut has an empty stock field, and its five cells hold the origin's two
amounts, all stock released by closed windows, and the fired window's stock. -/
theorem Reach.fired_inventory {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    (reach : Reach origin released (.fired input event)) :
    event.state.cut.stock = 0#u32 ∧
      inventory event.state.cut =
        origin.west_amount.val + origin.east_amount.val + released + input.stock.val ∧
      cellTotal event.state.cut.amounts =
        origin.west_amount.val + origin.east_amount.val + released + input.stock.val := by
  obtain ⟨c, h⟩ := reach.good
  have conserved := h.conserved
  have amounts := c.amounts
  have zero : event.state.cut.stock.val = 0 := by
    have hz : (0#u32 : U32).val = 0 := rfl
    rw [h.empty, hz]
  unfold inventory originalInventory at conserved
  unfold inventory
  exact ⟨h.empty, by omega, by omega⟩

/-- The amounts of any reachable closed cut: the origin's two amounts and all released stock. -/
theorem Reach.closed_amounts {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed)) :
    closed.west_amount.val + closed.east_amount.val =
      origin.west_amount.val + origin.east_amount.val + released :=
  reach.good.amounts

/-- A reachable closed cut has the origin's two parents. -/
theorem Reach.closed_parents {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed)) :
    closed.west = origin.west ∧ closed.east = origin.east :=
  ⟨reach.good.west, reach.good.east⟩

/-- A reachable live owner carries the origin's work limit, and its clock is below the work
spent so far. -/
theorem Reach.live_clock {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live)) :
    live.state.work.limit = origin.work_limit ∧
      live.state.cut.tick.val < origin.work_limit.val - live.state.work.remaining.val := by
  obtain ⟨c, h⟩ := reach.good
  have limit : live.state.work.limit = origin.work_limit := h.limit.trans c.limit
  refine ⟨limit, ?_⟩
  have paid := h.tickPaid
  rw [limit] at paid
  exact paid

/-- The clock of a reachable owner in any phase is below the work spent on its ledger. -/
theorem Reach.tick_paid {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) :
    phase.tick.val < phase.work.limit.val - phase.work.remaining.val := by
  have good := reach.good
  cases phase with
  | live _ _ => exact good.2.tickPaid
  | fired _ _ => exact good.2.tickPaid
  | closed _ => exact good.clock

/-! The window physics on any reachable window. -/

/-- When a reachable live owner fires, the guarded amount on that slab meets its window's
threshold at a time `t` in `(0, 1]` and stays strictly below it on `[0, t)`. -/
theorem Reach.fired_first_contact {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode} {event : episode.Rt0Event}
    (reach : Reach origin released (.live input live))
    (returned : episode.step_rt0_episode live = ok (.Fired event)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, guardedAmountAt live t = thresholdValue input.threshold ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, guardedAmountAt live u < thresholdValue input.threshold :=
  fired_threshold_contact reach.live returned

/-! Closed cuts. -/

/-- The clock of a reachable closed cut is below its spent work. -/
theorem Reach.closed_clock {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed)) :
    ClockPaid closed :=
  reach.good.clock

/-- The parents of a reachable closed cut pass the three parent checks of the remesh. -/
theorem Reach.closed_parents_admitted {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed)) :
    ParentsAdmitted closed.west closed.east :=
  reach.good.parents

/-- A refused reopen of a reachable closed cut, whatever the window, reports none of
`NonperiodicParents`, `NonintegralMidpoint` and `CoarseSourceRange`. -/
theorem Reach.reopen_parent_checks_pass {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {refusal : episode.Rt0ReopenRefusal}
    (reach : Reach origin released (.closed closed))
    (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
    refusal.reason ≠ .NonperiodicParents ∧ refusal.reason ≠ .NonintegralMidpoint ∧
      refusal.reason ≠ .CoarseSourceRange :=
  RT0Episode.reopen_parent_checks_pass reach.good returned

/-! Reopening every closed cut of a run. -/

/-- The start of a run returned an owner. -/
theorem Reach.started {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) :
    ∃ live, episode.start_rt0_episode origin = ok (.Ok live) := by
  induction reach with
  | start returned => exact ⟨_, returned⟩
  | next _ _ ih => exact ih

/-- `repair_request` reads only the parents, the candidate, the fine sources and the budget. -/
theorem repair_request_congr {a b : episode.Rt0EpisodeInput} (west : a.west = b.west)
    (east : a.east = b.east) (candidate : a.candidate = b.candidate)
    (sources : a.fine_sources = b.fine_sources) (budget : a.budget = b.budget) :
    episode.repair_request a = episode.repair_request b := by
  unfold episode.repair_request
  rw [west, east, candidate, sources, budget]

/-- The word one above the quarter of an east amount: `E / 4 + 1` is at most `2 ^ 30`. -/
def quarterAbove (east : U32) : U32 :=
  UScalar.ofNat (east.val / 4 + 1) (by
    have bound : east.val ≤ 4294967295 := by scalar_tac
    have cap : UScalar.cMax .U32 = 4294967295 := rfl
    omega)

theorem quarterAbove_val (east : U32) : (quarterAbove east).val = east.val / 4 + 1 := by
  unfold quarterAbove
  simp

/-- The window of `Reach.reopen_exists`: the origin's candidate, fine sources and budget, stock
one, and the singleton band and integral threshold one word above the closed quarter. -/
def retryWindow (origin : episode.Rt0EpisodeInput) (closed : episode.Rt0Closed) :
    episode.Rt0Window where
  stock := 1#u32
  candidate := origin.candidate
  fine_sources := origin.fine_sources
  budget := origin.budget
  guard := ⟨quarterAbove closed.east_amount, quarterAbove closed.east_amount⟩
  threshold := ⟨quarterAbove closed.east_amount, 1#u32⟩

/-- Every closed cut of a run with remaining work reopens. `retryWindow` opens it: the split
has no refusal, the singleton band one word above the quarter is ordered, encloses its threshold
and is not yet reached, and the request equals the one the origin's start certified. -/
theorem Reach.reopen_exists {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} (reach : Reach origin released (.closed closed))
    (credit : 0 < closed.work.remaining.val) :
    ∃ window live, episode.reopen_rt0_episode closed window = ok (.Ok live) := by
  obtain ⟨first, started⟩ := reach.started
  have between : Between origin released closed := reach.good
  have request := opened_request started
  have checked := (startup_sound started).checked
  let window := retryWindow origin closed
  have sameRequest : episode.repair_request (reopenInput closed window) =
      episode.repair_request origin :=
    repair_request_congr between.west between.east rfl rfl rfl
  have above := quarterAbove_val closed.east_amount
  obtain ⟨cut, cutCall⟩ := (start_cut_accepts_iff (reopenInput closed window) closed.tick).mpr
    ⟨⟨le_rfl, by change 0 < (1#u32 : U32).val; decide, by
        change closed.east_amount.val / 4 < (quarterAbove closed.east_amount).val
        omega⟩,
      by change 0 < (1#u32 : U32).val; decide, by
        change (quarterAbove closed.east_amount).val * 1 ≤ (quarterAbove closed.east_amount).val
        omega, by
        change (quarterAbove closed.east_amount).val ≤ (quarterAbove closed.east_amount).val * 1
        omega⟩
  have nonzero : closed.work.remaining ≠ 0#u16 := by scalar_tac
  obtain ⟨rest, paid, _⟩ := spec_imp_exists
    (U16.sub_spec (x := closed.work.remaining) (y := 1#u16) (by scalar_tac))
  have unfolded : episode.reopen_rt0_episode closed window =
      (do
        let r ← episode.open_window (reopenInput closed window) closed.tick closed.work
        match r with
        | .Ok live => ok (.Ok live)
        | .Err refusal => ok (.Err ⟨{ closed with work := refusal.work }, refusal.reason⟩)) :=
    rfl
  refine ⟨window, ?_⟩
  rw [unfolded]
  simp only [episode.open_window, if_neg nonzero, paid, bind_tc_ok, cutCall, sameRequest,
    request, checked]
  exact ⟨_, rfl⟩

/-! The work ledger along a run. -/

/-- A `Next` step from a phase that satisfies its invariant keeps the work limit and lowers
the remaining work by exactly its `cost`. -/
theorem Next.ledger {origin : episode.Rt0EpisodeInput} {released released' cost : ℕ}
    {phase phase' : Phase} (good : phase.Good origin released)
    (step : Next (released, phase) cost (released', phase')) :
    phase'.work.limit = phase.work.limit ∧
      phase'.work.remaining.val + cost = phase.work.remaining.val := by
  cases step with
  | advance returned =>
    have spec := step_spec _ good.2.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec with
    | advanced paid _ _ _ => exact ⟨rfl, paid⟩
  | stepRefused returned =>
    have spec := step_spec _ good.2.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec with
    | exhausted _ => exact ⟨rfl, rfl⟩
    | amountRange paid _ => exact ⟨rfl, paid⟩
    | depositRange paid _ _ _ => exact ⟨rfl, paid⟩
  | narrowed returned =>
    obtain ⟨_, _, _, _, rfl⟩ := narrow_guard_accepts_iff.mp returned
    exact ⟨rfl, rfl⟩
  | narrowRefused returned =>
    rw [narrow_refused_owner returned]
    exact ⟨rfl, rfl⟩
  | fire returned =>
    have spec := step_spec _ good.2.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec with
    | fired paid _ _ _ _ => exact ⟨rfl, paid⟩
  | closeRefused returned =>
    obtain ⟨shape, cases⟩ := close_refused returned
    have limit := congrArg (fun e : episode.Rt0Event => e.state.work.limit) shape
    refine ⟨limit, ?_⟩
    rcases cases with ⟨reason, same⟩ | ⟨reason, paid, _⟩
    · simp only [Phase.work, reason, same, closeCost, Nat.add_zero]
    · simpa only [Phase.work, reason, closeCost] using paid
  | close returned =>
    obtain ⟨_, limit, paid, _, _⟩ := close_ledger good.2 returned
    exact ⟨limit, paid⟩
  | @reopenRefused _ closed _ refusal returned =>
    obtain ⟨_, limit, remaining, cause⟩ := reopen_refused returned
    refine ⟨limit, ?_⟩
    change refusal.closed.work.remaining.val + reopenCost refusal.reason = closed.work.remaining.val
    generalize refusal.reason = reason at cause ⊢
    cases cause with
    | exhausted empty =>
      change _ + 0 = _
      omega
    | cut positive _ failed =>
      cases failed <;> (change _ + 1 = _; omega)
    | geometry positive _ _ failed =>
      cases failed <;> (change _ + 1 = _; omega)
    | repair positive _ _ _ _ _ =>
      change _ + 1 = _
      omega
  | @reopen _ closed window _ returned =>
    have spec := reopen_spec closed window
    rw [returned, WP.spec_ok] at spec
    exact ⟨spec.limit, spec.paid⟩

theorem Counted.reach {origin : episode.Rt0EpisodeInput} {paid released : ℕ} {phase : Phase}
    (counted : Counted origin paid released phase) : Reach origin released phase := by
  induction counted with
  | start returned => exact .start returned
  | next _ step ih => exact ih.next step

theorem Reach.counted {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) : ∃ paid, Counted origin paid released phase := by
  induction reach with
  | start returned => exact ⟨1, .start returned⟩
  | next _ step ih =>
    obtain ⟨_, counted⟩ := ih
    exact ⟨_, counted.next step⟩

/-- The ledger at the end of a counted run has the origin's limit, and `paid` plus the
remaining work is that limit. -/
theorem Counted.ledger {origin : episode.Rt0EpisodeInput} {paid released : ℕ} {phase : Phase}
    (counted : Counted origin paid released phase) :
    phase.work.limit = origin.work_limit ∧
      paid + phase.work.remaining.val = origin.work_limit.val := by
  induction counted with
  | @start live returned =>
    have h := startup_sound returned
    have spent : live.state.work.remaining.val + 1 = origin.work_limit.val := h.paid
    exact ⟨h.limit, by change 1 + live.state.work.remaining.val = _; omega⟩
  | next prior step ih =>
    obtain ⟨limit, remaining⟩ := Next.ledger prior.reach.good step
    exact ⟨limit.trans ih.1, by omega⟩

/-- Along any counted run, `paid` is at most the origin's work limit. -/
theorem Counted.paid_le_limit {origin : episode.Rt0EpisodeInput} {paid released : ℕ}
    {phase : Phase} (counted : Counted origin paid released phase) :
    paid ≤ origin.work_limit.val := by
  have ledger := counted.ledger.2
  omega

/-- The clock at the end of a counted run is below `paid`. -/
theorem Counted.tick_lt_paid {origin : episode.Rt0EpisodeInput} {paid released : ℕ}
    {phase : Phase} (counted : Counted origin paid released phase) : phase.tick.val < paid := by
  have tick := counted.reach.tick_paid
  obtain ⟨limit, ledger⟩ := counted.ledger
  rw [limit] at tick
  omega

end Navier.HangingFaceFluxSource.RT0Episode
