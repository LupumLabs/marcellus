import Navier.Source.Funs

/-!
Equations about the actual lowered production calls, including the returned
borrow state. Floating-point fields are preserved as opaque data here. These
theorems prove no FFT equation or numerical acceptance predicate. The generic
preparation boundary supplies positive commit allowance; the numerical builder
and full preparation call graph remain outside this generated boundary.
-/

namespace Navier.SourceProofs

open Aeneas Aeneas.Std Result WP
open NavierSource.hybrid

variable {X Report : Type}

theorem no_delays_preserves_budget (budget : DelayBudget) (empty : budget.accepted = 0#u64) :
    DelayBudget.charge_attempt budget = ok (.Err .Delays, budget) := by
  simp [DelayBudget.charge_attempt, empty]

theorem no_attempts_preserves_budget (budget : DelayBudget)
    (available : budget.accepted ≠ 0#u64) (empty : budget.attempts = 0#u64) :
    DelayBudget.charge_attempt budget = ok (.Err .Attempts, budget) := by
  simp [DelayBudget.charge_attempt, available, empty]

theorem attempt_charges_only_work (budget : DelayBudget)
    (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val) :
    ∃ remaining, remaining.val + 1 = budget.attempts.val ∧
      DelayBudget.charge_attempt budget = ok (.Ok (), { budget with attempts := remaining }) := by
  obtain ⟨remaining, hremaining, hvalue, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := budget.attempts) (y := 1#u64) (by scalar_tac))
  have ha : budget.accepted ≠ 0#u64 := by scalar_tac
  have ht : budget.attempts ≠ 0#u64 := by scalar_tac
  exact ⟨remaining, by scalar_tac, by
    simp [DelayBudget.charge_attempt, ha, ht, hremaining]⟩

theorem commit_installs_prepared_candidate (prepared : PreparedDelay X Report)
    (available : 0 < prepared.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.remaining.val ∧
      PreparedDelay.commit prepared =
        ok ((prepared.state, prepared.acceptance),
          { prepared with state := prepared.candidate, remaining := remaining }) := by
  obtain ⟨remaining, hremaining, hvalue, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := prepared.remaining) (y := 1#u64) (by scalar_tac))
  exact ⟨remaining, by scalar_tac, by
    simp [PreparedDelay.commit, core.mem.replace, hremaining]⟩

/-- The actual caller retains the full mutable return, not only its receipt. -/
theorem caller_installs_same_candidate (prepared : PreparedDelay X Report)
    (available : 0 < prepared.remaining.val) :
    ∃ remaining, remaining.val + 1 = prepared.remaining.val ∧
      commit_delay_extraction_root prepared =
        ok ((prepared.state, prepared.acceptance),
          { prepared with state := prepared.candidate, remaining := remaining }) := by
  obtain ⟨remaining, count, installed⟩ := commit_installs_prepared_candidate prepared available
  exact ⟨remaining, count, by simp [commit_delay_extraction_root, installed]⟩

end Navier.SourceProofs

/-- info: 'Navier.SourceProofs.no_delays_preserves_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.no_delays_preserves_budget
/-- info: 'Navier.SourceProofs.no_attempts_preserves_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.no_attempts_preserves_budget
/-- info: 'Navier.SourceProofs.attempt_charges_only_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.attempt_charges_only_work
/-- info: 'Navier.SourceProofs.commit_installs_prepared_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.commit_installs_prepared_candidate
/-- info: 'Navier.SourceProofs.caller_installs_same_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.caller_installs_same_candidate
