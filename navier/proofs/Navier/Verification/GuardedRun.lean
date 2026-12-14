import Navier.Verification.GuardedContinuationInvariant

/-! Actual runner factory custody, fuel debit and consuming cancellation.
Batch admission and the execution loop remain separate correspondence obligations.
Cancellation equations restore retained fields; native disposal is separate.
-/
namespace Navier.Verification.GuardedRun

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open Navier.Verification.GuardedContinuationInvariant

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem factory_total (pending : PendingGuardedDelay) (fuel : Fuel) :
    ∃ back, GuardedRun.from_pending pending fuel = ok (⟨pending, fuel⟩, back) :=
  ⟨_, rfl⟩

theorem factory_custody (pending : PendingGuardedDelay) (fuel : Fuel)
    (returned : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (actual : GuardedRun.from_pending pending fuel = ok (returned, back)) :
    returned.pending = pending ∧ returned.fuel = fuel := by
  obtain ⟨expected, called⟩ := factory_total pending fuel
  rw [called] at actual
  cases actual
  exact ⟨rfl, rfl⟩

theorem factory_preserves_invariant (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (fuel : Fuel)
    (returned : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (actual : GuardedRun.from_pending pending fuel = ok (returned, back))
    (valid : Invariant staged manifest request pending) :
    Invariant staged manifest request returned.pending := by
  rw [(factory_custody pending fuel returned back actual).1]
  exact valid

theorem factory_preserves_history (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay) (fuel : Fuel)
    (returned : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (actual : GuardedRun.from_pending pending fuel = ok (returned, back))
    (history : History staged manifest request pending) :
    History staged manifest request returned.pending := by
  rw [(factory_custody pending fuel returned back actual).1]
  exact history

/-- Restoration is stated for the actual returned payload, not an arbitrary replacement. -/
theorem factory_restores_source (pending : PendingGuardedDelay) (fuel : Fuel)
    (returned : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (actual : GuardedRun.from_pending pending fuel = ok (returned, back)) :
    back returned = pending := by
  simp only [GuardedRun.from_pending, Result.ok.injEq, Prod.mk.injEq] at actual
  obtain ⟨rfl, rfl⟩ := actual
  rfl

theorem cancel_total (run : GuardedRun) :
    GuardedRun.cancel run = ok (run.fuel, run) := rfl

/-- The restored payload contains the retained owner, rather than the staged candidate. -/
theorem cancel_custody (run restored : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    fuel = run.fuel ∧ restored = run := by
  rw [cancel_total] at actual
  cases actual
  exact ⟨rfl, rfl⟩

theorem factory_cancel_restores_pending (pending : PendingGuardedDelay) (issued : Fuel)
    (run restored : GuardedRun) (back : GuardedRun → PendingGuardedDelay) (fuel : Fuel)
    (factory : GuardedRun.from_pending pending issued = ok (run, back))
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    fuel = issued ∧ back restored = pending := by
  obtain ⟨retainedFuel, retainedRun⟩ := cancel_custody run restored fuel actual
  refine ⟨retainedFuel.trans (factory_custody pending issued run back factory).2, ?_⟩
  rw [retainedRun]
  exact factory_restores_source pending issued run back factory

theorem pending_factory_cancel_restores_stage (staged : StagedEpisodeDelay) (manifest : Manifest)
    (request : DelayRequest) (pending : PendingGuardedDelay)
    (pendingBack : PendingGuardedDelay → StagedEpisodeDelay) (issued : Fuel)
    (run restored : GuardedRun) (runBack : GuardedRun → PendingGuardedDelay) (fuel : Fuel)
    (pendingFactory : PendingGuardedDelay.from_staged staged manifest request = ok (pending, pendingBack))
    (runFactory : GuardedRun.from_pending pending issued = ok (run, runBack))
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    pendingBack (runBack restored) = staged := by
  rw [(factory_cancel_restores_pending pending issued run restored runBack fuel runFactory actual).2]
  exact (Navier.Verification.GuardedContinuation.pending_from_staged_custody staged manifest request
    pending pendingBack pendingFactory).2.2

theorem cancel_retains_state (run restored : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    restored.pending.staged.prepared.prepared.state =
      run.pending.staged.prepared.prepared.state := by
  rw [(cancel_custody run restored fuel actual).2]

theorem cancel_retains_allowance (run restored : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    restored.pending.staged.prepared.prepared.remaining =
      run.pending.staged.prepared.prepared.remaining := by
  rw [(cancel_custody run restored fuel actual).2]

theorem cancel_retains_ledger (run restored : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    restored.pending.staged.radius = run.pending.staged.radius ∧
    restored.pending.staged.elapsed = run.pending.staged.elapsed ∧
    restored.pending.staged.ordinal = run.pending.staged.ordinal ∧
    restored.pending.staged.packet = run.pending.staged.packet := by
  rw [(cancel_custody run restored fuel actual).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem charge_exhausted (fuel : Fuel) (empty : fuel.remaining = 0#usize) :
    Fuel.charge fuel = ok (false, fuel) := by
  simp only [Fuel.charge, empty, ↓reduceIte]

theorem charge_positive (fuel : Fuel) (nonempty : fuel.remaining ≠ 0#usize) :
    ∃ after, Fuel.charge fuel = ok (true, after) ∧
      after.remaining.val + 1 = fuel.remaining.val := by
  obtain ⟨remaining, subtracted, amount⟩ :=
    WP.spec_imp_exists (Usize.sub_spec (x := fuel.remaining) (y := 1#usize) (by scalar_tac))
  refine ⟨⟨remaining⟩, ?_, ?_⟩
  · simp only [Fuel.charge, nonempty, ↓reduceIte, subtracted, bind_tc_ok]
  · scalar_tac

/-- A reached operation consumes exactly one credit; exhaustion consumes none. -/
theorem charge_accounting (fuel after : Fuel) (reached : Bool)
    (actual : Fuel.charge fuel = ok (reached, after)) :
    after.remaining.val + (if reached then 1 else 0) = fuel.remaining.val := by
  by_cases empty : fuel.remaining = 0#usize
  · rw [charge_exhausted fuel empty] at actual
    cases actual
    simp
  · obtain ⟨next, called, amount⟩ := charge_positive fuel empty
    rw [called] at actual
    cases actual
    simpa only [↓reduceIte] using amount

theorem cancel_retains_reached_debit (before : Fuel) (reached : Bool)
    (run restored : GuardedRun) (fuel : Fuel)
    (charged : Fuel.charge before = ok (reached, run.fuel))
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    fuel.remaining.val + (if reached then 1 else 0) = before.remaining.val := by
  rw [(cancel_custody run restored fuel actual).1]
  exact charge_accounting before run.fuel reached charged

end Navier.Verification.GuardedRun

/-- info: 'Navier.Verification.GuardedRun.factory_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_total
/-- info: 'Navier.Verification.GuardedRun.factory_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_custody
/-- info: 'Navier.Verification.GuardedRun.factory_preserves_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_preserves_invariant
/-- info: 'Navier.Verification.GuardedRun.factory_preserves_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_preserves_history
/-- info: 'Navier.Verification.GuardedRun.factory_restores_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_restores_source
/-- info: 'Navier.Verification.GuardedRun.charge_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.charge_exhausted
/-- info: 'Navier.Verification.GuardedRun.charge_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.charge_positive
/-- info: 'Navier.Verification.GuardedRun.charge_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.charge_accounting

/-- info: 'Navier.Verification.GuardedRun.cancel_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_total
/-- info: 'Navier.Verification.GuardedRun.cancel_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_custody
/-- info: 'Navier.Verification.GuardedRun.factory_cancel_restores_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.factory_cancel_restores_pending
/-- info: 'Navier.Verification.GuardedRun.pending_factory_cancel_restores_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.pending_factory_cancel_restores_stage
/-- info: 'Navier.Verification.GuardedRun.cancel_retains_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_retains_state
/-- info: 'Navier.Verification.GuardedRun.cancel_retains_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_retains_allowance
/-- info: 'Navier.Verification.GuardedRun.cancel_retains_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_retains_ledger
/-- info: 'Navier.Verification.GuardedRun.cancel_retains_reached_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRun.cancel_retains_reached_debit
