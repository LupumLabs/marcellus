import Navier.HangingFaceFluxSource.RT0Episode.Close

/-! Reopening a closed cut under a new window, and the invariants carried by the whole
refine, transport, fire, coarsen and reopen cycle. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

open RT0Repair (netWord)

set_option autoImplicit false

/-- The input that reopen passes to the shared remesh: the closed parents and amounts,
the new window, and the carried limit. -/
def reopenInput (closed : episode.Rt0Closed) (window : episode.Rt0Window) :
    episode.Rt0EpisodeInput :=
  ⟨closed.west, closed.east, closed.west_amount, closed.east_amount, window.stock,
    window.candidate, window.fine_sources, window.budget, window.guard, window.threshold,
    closed.work.limit⟩

/-- Reopen returns on every closed cut and window. It either opens the shared remesh at
the closed clock and ledger or returns the closed cut with the remesh's refusal ledger. -/
theorem reopen_spec (closed : episode.Rt0Closed) (window : episode.Rt0Window) :
    episode.reopen_rt0_episode closed window ⦃ out => match out with
      | .Ok live => Opened (reopenInput closed window) closed.tick closed.work live
      | .Err refusal => refusal.closed = { closed with work := refusal.closed.work } ∧
          OpenRefused (reopenInput closed window) closed.tick closed.work
            ⟨refusal.reason, refusal.closed.work⟩ ⦄ := by
  unfold episode.reopen_rt0_episode
  step with open_window_spec as ⟨r, hr⟩
  cases r with
  | Ok live => exact hr
  | Err refusal => exact ⟨rfl, hr⟩

/-- Theorem D. A reopened window is live for the synthesized input, so every live theorem
applies to it unchanged. The clock continues and the ledger carries one more debit. -/
theorem live_of_reopen {closed : episode.Rt0Closed} {window : episode.Rt0Window}
    {live : episode.Rt0Episode} (clock : ClockPaid closed)
    (returned : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
    Live (reopenInput closed window) live ∧ live.state.cut.tick = closed.tick ∧
      live.state.work.limit = closed.work.limit ∧
      live.state.work.remaining.val + 1 = closed.work.remaining.val := by
  have spec := reopen_spec closed window
  rw [returned, WP.spec_ok] at spec
  refine ⟨spec.live rfl ?_, spec.cut.tick, spec.limit, spec.paid⟩
  unfold ClockPaid at clock
  omega

/-- A refused reopen returns the closed cut with only its work changed. The ledger keeps
its limit and at most one debit, and the reason has its exact remesh provenance. -/
theorem reopen_refused {closed : episode.Rt0Closed} {window : episode.Rt0Window}
    {refusal : episode.Rt0ReopenRefusal}
    (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
    refusal.closed = { closed with work := refusal.closed.work } ∧
      refusal.closed.work.limit = closed.work.limit ∧
      refusal.closed.work.remaining.val = closed.work.remaining.val - 1 ∧
      OpenCause (reopenInput closed window) closed.tick closed.work refusal.reason := by
  have spec := reopen_spec closed window
  rw [returned, WP.spec_ok] at spec
  obtain ⟨owner, limit, remaining, cause⟩ := spec
  exact ⟨owner, limit, remaining, cause⟩

/-- A reached reopen that refuses retains exactly one debit. -/
theorem reopen_refused_paid {closed : episode.Rt0Closed} {window : episode.Rt0Window}
    {refusal : episode.Rt0ReopenRefusal} (credit : 0 < closed.work.remaining.val)
    (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
    refusal.closed.work.remaining.val + 1 = closed.work.remaining.val := by
  have remaining := (reopen_refused returned).2.2.1
  omega

/-- Without credit the reopen returns the very closed cut it received. -/
theorem reopen_without_credit {closed : episode.Rt0Closed} {window : episode.Rt0Window}
    (empty : closed.work.remaining = 0#u16) :
    episode.reopen_rt0_episode closed window = ok (.Err ⟨closed, .WorkExhausted⟩) := by
  simp only [episode.reopen_rt0_episode, episode.open_window, if_pos empty, bind_tc_ok]

/-- Refusal precedence of reopen. The reason is that of the first failing check of the
shared remesh on the synthesized input, in the order of `open_refusal_iff`: credit, guard
order, stock, initial contact, threshold denominator, threshold band, periodic parents,
midpoints, coarse source, fine sources, then the verifier. Exhaustion precedes every other
check and returns the closed cut unchanged. -/
theorem reopen_refusal_iff (closed : episode.Rt0Closed) (window : episode.Rt0Window)
    (reason : episode.Rt0StartError) :
    (∃ refusal, episode.reopen_rt0_episode closed window = ok (.Err refusal) ∧
      refusal.reason = reason) ↔
      OpenCause (reopenInput closed window) closed.tick closed.work reason := by
  constructor
  · rintro ⟨refusal, returned, rfl⟩
    exact (reopen_refused returned).2.2.2
  · intro cause
    obtain ⟨refusal, call, same⟩ := (open_refusal_iff _ _ _ _).mpr cause
    have unfolded : episode.reopen_rt0_episode closed window =
        (do
          let r ← episode.open_window (reopenInput closed window) closed.tick closed.work
          match r with
          | .Ok live => ok (.Ok live)
          | .Err refusal => ok (.Err ⟨{ closed with work := refusal.work }, refusal.reason⟩)) :=
      rfl
    rw [unfolded, call, bind_tc_ok]
    exact ⟨_, rfl, same⟩

/-- The three remesh checks that read only the two parents: periodicity, integral
midpoints of the east parent, and a coarse source that fits one signed word. -/
structure ParentsAdmitted (west east : leaf.Rt0Faces) : Prop where
  periodic : west.east.val = east.west.val ∧ west.west.val = east.east.val ∧
    west.south.val = west.north.val ∧ east.south.val = east.north.val
  midpoints : IntegralMidpoints east
  coarse : -2147483648 ≤ netWord west ∧ netWord west ≤ 2147483647

/-- A window input in the lineage of `origin`: the same parents and limit, and two
amounts that gained exactly the stock `released` by earlier windows. -/
structure Chained (origin : episode.Rt0EpisodeInput) (released : ℕ)
    (input : episode.Rt0EpisodeInput) : Prop where
  west : input.west = origin.west
  east : input.east = origin.east
  limit : input.work_limit = origin.work_limit
  amounts : input.west_amount.val + input.east_amount.val =
    origin.west_amount.val + origin.east_amount.val + released

/-- A closed cut in the lineage of `origin` whose clock is paid and whose parents
passed every parent check when a window opened on them. -/
structure Between (origin : episode.Rt0EpisodeInput) (released : ℕ)
    (closed : episode.Rt0Closed) : Prop where
  west : closed.west = origin.west
  east : closed.east = origin.east
  limit : closed.work.limit = origin.work_limit
  amounts : closed.west_amount.val + closed.east_amount.val =
    origin.west_amount.val + origin.east_amount.val + released
  clock : ClockPaid closed
  parents : ParentsAdmitted closed.west closed.east

theorem chained_origin (origin : episode.Rt0EpisodeInput) : Chained origin 0 origin :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every live cut of a chained window holds the origin's two amounts, all stock
released before it, and its own stock. -/
theorem Chained.inventory {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (c : Chained origin released input) (h : Live input live) :
    inventory live.state.cut =
      origin.west_amount.val + origin.east_amount.val + released + input.stock.val := by
  rw [h.conserved]
  unfold originalInventory
  have amounts := c.amounts
  omega

/-- Closing a released window extends the lineage by exactly that window's stock. -/
theorem close_between {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event} {closed : episode.Rt0Closed}
    (c : Chained origin released input) (h : Released input event)
    (returned : episode.close_rt0_event event = ok (.Ok closed)) :
    Between origin (released + input.stock.val) closed := by
  obtain ⟨west, east, _⟩ := close_parents h returned
  obtain ⟨_, total⟩ := close_conserves h returned
  obtain ⟨_, _, _, limit, clock⟩ := close_ledger h returned
  obtain ⟨periodic, midpoints, coarse⟩ := h.request.parents
  refine ⟨west.trans c.west, east.trans c.east, limit.trans c.limit, ?_, clock, ?_⟩
  · rw [total]
    unfold originalInventory
    have amounts := c.amounts
    omega
  · rw [west, east]
    exact ⟨periodic, midpoints, coarse⟩

/-- Reopening continues the lineage with the same released stock, and the new window is
live. -/
theorem reopen_chained {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {live : episode.Rt0Episode}
    (b : Between origin released closed)
    (returned : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
    Chained origin released (reopenInput closed window) ∧ Live (reopenInput closed window) live :=
  ⟨⟨b.west, b.east, b.limit, b.amounts⟩, (live_of_reopen b.clock returned).1⟩

/-- A refused reopen keeps the lineage, so the caller may propose another window. -/
theorem reopen_refused_between {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {refusal : episode.Rt0ReopenRefusal}
    (b : Between origin released closed)
    (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
    Between origin released refusal.closed := by
  obtain ⟨owner, limit, remaining, _⟩ := reopen_refused returned
  have west : refusal.closed.west = closed.west := by rw [owner]
  have east : refusal.closed.east = closed.east := by rw [owner]
  have tick : refusal.closed.tick = closed.tick := by rw [owner]
  have westAmount : refusal.closed.west_amount = closed.west_amount := by rw [owner]
  have eastAmount : refusal.closed.east_amount = closed.east_amount := by rw [owner]
  refine ⟨west.trans b.west, east.trans b.east, limit.trans b.limit, ?_, ?_, ?_⟩
  · rw [westAmount, eastAmount]
    exact b.amounts
  · have clock := b.clock
    unfold ClockPaid at clock ⊢
    rw [tick, limit]
    omega
  · rw [west, east]
    exact b.parents

/-- Theorem E. One cycle carries the lineage invariant from a chained window to the next:
the released stock grows by the closed window's stock and the reopened window is live.
Induction over cycles from `chained_origin` gives the total for any number of windows. -/
theorem cycle_chain {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event} {closed : episode.Rt0Closed}
    {window : episode.Rt0Window} {live : episode.Rt0Episode}
    (c : Chained origin released input) (h : Released input event)
    (closing : episode.close_rt0_event event = ok (.Ok closed))
    (reopening : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
    Chained origin (released + input.stock.val) (reopenInput closed window) ∧
      Live (reopenInput closed window) live :=
  reopen_chained (close_between c h closing) reopening

/-- Theorem E, single step. Across a close and a reopen the inventory grows by exactly the
new window's stock. The inventory at fire is the window's original inventory. -/
theorem cycle_inventory {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {live : episode.Rt0Episode}
    (h : Released input event) (closing : episode.close_rt0_event event = ok (.Ok closed))
    (reopening : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
    inventory live.state.cut = inventory event.state.cut + window.stock.val ∧
      inventory event.state.cut = originalInventory input := by
  obtain ⟨total, conserved⟩ := close_conserves h closing
  have next := (live_of_reopen (close_ledger h closing).2.2.2.2 reopening).1
  refine ⟨?_, total.symm.trans conserved⟩
  rw [next.conserved, ← total]
  rfl

/-- The reopened window targets the same prolongation as the closed one, so its repair
mismatch is measured against the field that closing returned to. -/
theorem reopen_same_target {input : episode.Rt0EpisodeInput} {event : episode.Rt0Event}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {live : episode.Rt0Episode}
    (h : Released input event) (closing : episode.close_rt0_event event = ok (.Ok closed))
    (reopening : episode.reopen_rt0_episode closed window = ok (.Ok live)) :
    live.state.repair.request.target = event.state.repair.request.target := by
  have next := (live_of_reopen (close_ledger h closing).2.2.2.2 reopening).1
  have prolonged : episode.prolong_flux closed.west closed.east =
      ok (some live.state.repair.request.target) := next.request.prolonged
  rw [(close_round_trip h closing).1] at prolonged
  injection prolonged with same
  injection same with same
  exact same.symm

/-- The three parent checks never refuse a reopen of a cut in a lineage, since its parents
passed them when the window opened. The remaining reasons are exhaustion and checks that read
the window. -/
theorem reopen_parent_checks_pass {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {closed : episode.Rt0Closed} {window : episode.Rt0Window} {refusal : episode.Rt0ReopenRefusal}
    (b : Between origin released closed)
    (returned : episode.reopen_rt0_episode closed window = ok (.Err refusal)) :
    refusal.reason ≠ .NonperiodicParents ∧ refusal.reason ≠ .NonintegralMidpoint ∧
      refusal.reason ≠ .CoarseSourceRange := by
  have cause := (reopen_refused returned).2.2.2
  have parents := b.parents
  refine ⟨fun same => ?_, fun same => ?_, fun same => ?_⟩ <;> rw [same] at cause
  · cases cause with
    | cut _ _ failed => cases failed
    | geometry _ _ _ failed => cases failed with | nonperiodic f => exact f parents.periodic
  · cases cause with
    | cut _ _ failed => cases failed
    | geometry _ _ _ failed => cases failed with | midpoint _ f => exact f parents.midpoints
  · cases cause with
    | cut _ _ failed => cases failed
    | geometry _ _ _ failed => cases failed with | coarse _ _ f => exact f parents.coarse

end Navier.HangingFaceFluxSource.RT0Episode
