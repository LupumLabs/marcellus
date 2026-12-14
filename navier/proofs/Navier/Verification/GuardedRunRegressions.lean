import Navier.Verification.GuardedRun

/-! Exhaustion, last credit and actual returned-payload regressions. -/
namespace Navier.Verification.GuardedRunRegressions

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid.program hybrid.reference_episode.guarded hybrid.reference_episode.guarded.run
open Navier.Verification.GuardedRun

set_option autoImplicit false

theorem exhausted_cannot_reach (after : Fuel) :
    Fuel.charge ⟨0#usize⟩ ≠ ok (true, after) := by
  intro actual
  rw [charge_exhausted ⟨0#usize⟩ rfl] at actual
  cases actual

theorem last_credit_is_consumed :
    Fuel.charge ⟨1#usize⟩ = ok (true, ⟨0#usize⟩) := by
  obtain ⟨after, called, amount⟩ := charge_positive ⟨1#usize⟩ (by scalar_tac)
  cases after with
  | mk remaining =>
    have empty : remaining = 0#usize := by scalar_tac
    subst remaining
    exact called

theorem returned_fuel_never_increases (fuel after : Fuel) (reached : Bool)
    (actual : Fuel.charge fuel = ok (reached, after)) :
    after.remaining.val ≤ fuel.remaining.val := by
  have amount := charge_accounting fuel after reached actual
  omega

theorem factory_cannot_substitute_pending (pending replacement : PendingGuardedDelay)
    (fuel : Fuel) (returned : GuardedRun) (back : GuardedRun → PendingGuardedDelay)
    (actual : GuardedRun.from_pending pending fuel = ok (returned, back))
    (different : pending ≠ replacement) : returned.pending ≠ replacement := by
  rw [(factory_custody pending fuel returned back actual).1]
  exact different

theorem cancel_exhausted (pending : PendingGuardedDelay) :
    GuardedRun.cancel ⟨pending, ⟨0#usize⟩⟩ = ok (⟨0#usize⟩, ⟨pending, ⟨0#usize⟩⟩) := rfl

theorem cancel_cannot_substitute_owner (run restored replacement : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored))
    (different : run ≠ replacement) : restored ≠ replacement := by
  rw [(cancel_custody run restored fuel actual).2]
  exact different

theorem cancel_cannot_install_candidate (run restored : GuardedRun) (fuel : Fuel)
    (actual : GuardedRun.cancel run = ok (fuel, restored))
    (different : run.pending.staged.prepared.prepared.state ≠
      run.pending.staged.prepared.prepared.candidate) :
    restored.pending.staged.prepared.prepared.state ≠
      run.pending.staged.prepared.prepared.candidate := by
  rw [cancel_retains_state run restored fuel actual]
  exact different

theorem cancel_cannot_refund_reached_credit (before : Fuel) (run restored : GuardedRun) (fuel : Fuel)
    (charged : Fuel.charge before = ok (true, run.fuel))
    (actual : GuardedRun.cancel run = ok (fuel, restored)) :
    fuel.remaining.val < before.remaining.val := by
  have amount := cancel_retains_reached_debit before true run restored fuel charged actual
  simp only [↓reduceIte] at amount
  omega

end Navier.Verification.GuardedRunRegressions

/-- info: 'Navier.Verification.GuardedRunRegressions.exhausted_cannot_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.exhausted_cannot_reach
/-- info: 'Navier.Verification.GuardedRunRegressions.last_credit_is_consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.last_credit_is_consumed
/-- info: 'Navier.Verification.GuardedRunRegressions.returned_fuel_never_increases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.returned_fuel_never_increases
/-- info: 'Navier.Verification.GuardedRunRegressions.factory_cannot_substitute_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.factory_cannot_substitute_pending

/-- info: 'Navier.Verification.GuardedRunRegressions.cancel_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.cancel_exhausted
/-- info: 'Navier.Verification.GuardedRunRegressions.cancel_cannot_substitute_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.cancel_cannot_substitute_owner
/-- info: 'Navier.Verification.GuardedRunRegressions.cancel_cannot_install_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.cancel_cannot_install_candidate
/-- info: 'Navier.Verification.GuardedRunRegressions.cancel_cannot_refund_reached_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedRunRegressions.cancel_cannot_refund_reached_credit
