import Navier.Orchestration

/-! Commit the checked caller's actual result and restore both owner budgets. -/

namespace Navier.SourceProofs.CheckedExecution

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (state : State) (budget : DelayBudget) (cells : Usize) (policy : InventoryPolicy)
  (checks : InventoryBudget) (preflight : Preflight) (build : Build)

abbrev RawReturn (E : Type) :=
  core.result.Result (State × InventoryAcceptance) (delay.CheckedPreparationError E) ×
    State × DelayBudget × InventoryBudget

theorem refusal (error : delay.CheckedPreparationError E)
    (back : Orchestration.PreparedResult E → State × DelayBudget) (returned : InventoryBudget)
    (actual : delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err error, back, returned)) :
    delay.execute_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err error, (back (.Err error)).1, (back (.Err error)).2, returned) := by
  simp! [delay.execute_checked_delay, actual]

theorem failure (error : Aeneas.Std.Error)
    (actual : delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .fail error) :
    delay.execute_checked_delay pre num state budget cells policy checks preflight build = .fail error := by
  simp! [delay.execute_checked_delay, actual]

theorem divergence
    (actual : delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .div) :
    delay.execute_checked_delay pre num state budget cells policy checks preflight build = .div := by
  simp! [delay.execute_checked_delay, actual]

theorem success (prepared : PreparedDelay State InventoryAcceptance)
    (back : Orchestration.PreparedResult E → State × DelayBudget) (returned : InventoryBudget)
    (actual : delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Ok prepared, back, returned)) (available : 0 < prepared.remaining.val) :
    ∃ remaining : U64, remaining.val + 1 = prepared.remaining.val ∧
      delay.execute_checked_delay pre num state budget cells policy checks preflight build =
        ok (.Ok (prepared.state, prepared.acceptance),
          (back (.Ok {prepared with state := prepared.candidate, remaining})).1,
          (back (.Ok {prepared with state := prepared.candidate, remaining})).2, returned) := by
  obtain ⟨remaining, count, committed⟩ := commit_installs_prepared_candidate prepared available
  exact ⟨remaining, count, by simp! [delay.execute_checked_delay, actual, committed]⟩

/-- Every ordinary checked outcome retains the checker debit and exact installed candidate. -/
def Checked (state : State) (budget : DelayBudget) (policy : InventoryPolicy) (checks : InventoryBudget)
    (candidate : State) (measured : Acceptance) (returned : RawReturn E) : Prop :=
  returned.2.2.1.attempts.val + 1 = budget.attempts.val ∧
    match returned.1 with
    | .Ok (retired, receipt) => retired = state ∧ returned.2.1 = candidate ∧
        returned.2.2.1.accepted.val + 1 = budget.accepted.val ∧ receipt.measured = measured ∧
        returned.2.2.2.remaining.val + 1 = checks.remaining.val ∧
        Policy.Accepted policy (Adapter.words (Construction.buffer state))
          (Adapter.words (Construction.buffer candidate)) receipt.inventory
    | .Err error => returned.2.1 = state ∧ returned.2.2.1.accepted = budget.accepted ∧
        ∃ refusal, error = .Inventory refusal ∧
          ((checks.remaining = 0#u64 ∧ refusal = .Work ∧ returned.2.2.2 = checks) ∨
           (returned.2.2.2.remaining.val + 1 = checks.remaining.val ∧
            Policy.Refused policy (Adapter.words (Construction.buffer state))
              (Adapter.words (Construction.buffer candidate)) refusal))

end Navier.SourceProofs.CheckedExecution

namespace Navier.SourceProofs.CheckedExecution

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (state : State) (budget : DelayBudget) (cells : Usize) (policy : Policy.AdmittedPolicy)
  (checks : InventoryBudget) (preflight : Preflight) (build : Build)
  (shape : policy.val.cells = cells) (builder : Builder)
  (ready : pre.call_once preflight state = ok (.Ok builder))
  (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val)
  (candidate : State) (measured : Acceptance)
  (built : num.call_once build (builder, state) = ok (.Ok (candidate, measured)))

include shape ready accepted attempts built

theorem checked_ordinary :
    ∃ returned, delay.execute_checked_delay pre num state budget cells policy.val checks preflight build = ok returned ∧
      Checked state budget policy.val checks candidate measured returned := by
  obtain ⟨work, ⟨result, back, returned⟩, actual, count, checked⟩ :=
    Orchestration.checked_ordinary pre num state budget cells policy checks preflight build
      shape builder ready accepted attempts candidate measured built
  cases result with
  | Err error =>
    obtain ⟨refused, same, restored, evidence⟩ := checked
    dsimp only at restored
    subst back
    have executed := refusal pre num state budget cells policy.val checks preflight build error _ returned actual
    have classification := Construction.Checked.refusal policy state candidate measured checks returned refused evidence
    exact ⟨_, executed, count, rfl, rfl, refused, same, classification⟩
  | Ok prepared =>
    obtain ⟨source, allowance, restored, evidence⟩ := checked
    dsimp only at restored
    subst back
    obtain ⟨remaining, debit, executed⟩ := success pre num state budget cells policy.val checks preflight build
      prepared _ returned actual (by simpa only [allowance] using accepted)
    obtain ⟨installed, receipt, charged, inventory⟩ := Construction.Checked.success policy state candidate
      prepared.candidate measured checks returned prepared.acceptance evidence
    exact ⟨_, executed, count, source, installed, by simpa only [Orchestration.restore, allowance] using debit, receipt, charged,
      by simpa only [installed] using inventory⟩

theorem checked_returns (returned : RawReturn E)
    (actual : delay.execute_checked_delay pre num state budget cells policy.val checks preflight build = ok returned) :
    Checked state budget policy.val checks candidate measured returned := by
  obtain ⟨result, equation, checked⟩ := checked_ordinary pre num state budget cells policy checks preflight build
    shape builder ready accepted attempts candidate measured built
  rw [actual] at equation
  cases equation
  exact checked

abbrev CertifiedOutcome :=
  { returned : RawReturn E // Checked state budget policy.val checks candidate measured returned }

noncomputable def certifiedExecute :
    Result (CertifiedOutcome (E := E) state budget policy checks candidate measured) :=
  match actual : delay.execute_checked_delay pre num state budget cells policy.val checks preflight build with
  | .ok returned => ok ⟨returned, checked_returns pre num state budget cells policy checks preflight build
      shape builder ready accepted attempts candidate measured built returned actual⟩
  | .fail error => .fail error
  | .div => .div

theorem certifiedExecute_erases :
    (do
      let returned ← certifiedExecute pre num state budget cells policy checks preflight build
        shape builder ready accepted attempts candidate measured built
      ok returned.val) = delay.execute_checked_delay pre num state budget cells policy.val checks preflight build := by
  unfold certifiedExecute
  split <;> simp_all

theorem certifiedExecute_ordinary :
    ∃ returned, certifiedExecute pre num state budget cells policy checks preflight build
      shape builder ready accepted attempts candidate measured built = ok returned := by
  obtain ⟨returned, actual, _⟩ := checked_ordinary pre num state budget cells policy checks preflight build
    shape builder ready accepted attempts candidate measured built
  unfold certifiedExecute
  split <;> simp_all

end Navier.SourceProofs.CheckedExecution

namespace Navier.SourceProofs.CheckedExecution

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

variable {Builder E Preflight Build : Type}

/-- Actual success discharges the preflight and numerical-result premises. -/
theorem success_trace
    (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
    (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
    (state : State) (budget : DelayBudget) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (checks : InventoryBudget) (preflight : Preflight) (build : Build)
    (retired : State) (receipt : InventoryAcceptance) (owner : State)
    (remaining : DelayBudget) (left : InventoryBudget)
    (actual : delay.execute_checked_delay pre num state budget cells policy.val checks preflight build =
      ok (.Ok (retired, receipt), owner, remaining, left)) :
    ∃ builder, policy.val.cells = cells ∧ pre.call_once preflight state = ok (.Ok builder) ∧
      num.call_once build (builder, state) = ok (.Ok (owner, receipt.measured)) ∧
      retired = state ∧ remaining.attempts.val + 1 = budget.attempts.val ∧
      remaining.accepted.val + 1 = budget.accepted.val ∧ left.remaining.val + 1 = checks.remaining.val ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer state))
        (Adapter.words (Construction.buffer owner)) receipt.inventory := by
  have no_refusal : ∀ error back returned,
      delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build =
        ok (.Err error, back, returned) → False := by
    intro error back returned prepared
    have impossible := refusal pre num state budget cells policy.val checks preflight build
      error back returned prepared
    rw [actual] at impossible
    cases impossible
  by_cases shape : policy.val.cells = cells
  · cases ready : pre.call_once preflight state with
    | fail error =>
      have impossible := failure pre num state budget cells policy.val checks preflight build error
        (Orchestration.preflight_failure pre num state budget cells policy.val checks preflight build shape error ready)
      rw [actual] at impossible
      cases impossible
    | div =>
      have impossible := divergence pre num state budget cells policy.val checks preflight build
        (Orchestration.preflight_divergence pre num state budget cells policy.val checks preflight build shape ready)
      rw [actual] at impossible
      cases impossible
    | ok decision =>
      cases decision with
      | Err error => exact False.elim (no_refusal _ _ _
          (Orchestration.preflight_refusal pre num state budget cells policy.val checks preflight build shape error ready))
      | Ok builder =>
        by_cases empty : budget.accepted = 0#u64
        · exact False.elim (no_refusal _ _ _
            (Orchestration.no_delays pre num state budget cells policy.val checks preflight build shape builder ready empty))
        by_cases noWork : budget.attempts = 0#u64
        · exact False.elim (no_refusal _ _ _
            (Orchestration.no_attempts pre num state budget cells policy.val checks preflight build
              shape builder ready empty noWork))
        have accepted : 0 < budget.accepted.val := by scalar_tac
        have attempts : 0 < budget.attempts.val := by scalar_tac
        cases built : num.call_once build (builder, state) with
        | fail error =>
          have impossible := failure pre num state budget cells policy.val checks preflight build error
            (Orchestration.build_failure pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts error built)
          rw [actual] at impossible
          cases impossible
        | div =>
          have impossible := divergence pre num state budget cells policy.val checks preflight build
            (Orchestration.build_divergence pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts built)
          rw [actual] at impossible
          cases impossible
        | ok result =>
          cases result with
          | Err error =>
            obtain ⟨_, _, prepared⟩ := Orchestration.build_refusal pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts error built
            exact False.elim (no_refusal _ _ _ prepared)
          | Ok pair =>
            rcases pair with ⟨candidate, measured⟩
            obtain ⟨count, origin, same, allowance, measured_eq, charged, inventory⟩ :=
              checked_returns pre num state budget cells policy checks preflight build
                shape builder ready accepted attempts candidate measured built _ actual
            change owner = candidate at same
            exact ⟨builder, shape, rfl, by simpa only [same, measured_eq] using built,
              origin, count, allowance, charged, by simpa only [same] using inventory⟩
  · exact False.elim (no_refusal _ _ _
      (Orchestration.shape_refusal pre num state budget cells policy.val checks preflight build shape))

theorem success_spec
    (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
    (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
    (state : State) (budget : DelayBudget) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (checks : InventoryBudget) (preflight : Preflight) (build : Build)
    (retired : State) (receipt : InventoryAcceptance) (owner : State)
    (remaining : DelayBudget) (left : InventoryBudget)
    (actual : delay.execute_checked_delay pre num state budget cells policy.val checks preflight build =
      ok (.Ok (retired, receipt), owner, remaining, left)) :
    retired = state ∧ remaining.attempts.val + 1 = budget.attempts.val ∧
      remaining.accepted.val + 1 = budget.accepted.val ∧ left.remaining.val + 1 = checks.remaining.val ∧
      Policy.Accepted policy.val (Adapter.words (Construction.buffer state))
        (Adapter.words (Construction.buffer owner)) receipt.inventory := by
  obtain ⟨_, _, _, _, evidence⟩ := success_trace pre num state budget cells policy checks preflight build
    retired receipt owner remaining left actual
  exact evidence

end Navier.SourceProofs.CheckedExecution

/-- info: 'Navier.SourceProofs.CheckedExecution.refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.refusal

/-- info: 'Navier.SourceProofs.CheckedExecution.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.failure

/-- info: 'Navier.SourceProofs.CheckedExecution.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.divergence

/-- info: 'Navier.SourceProofs.CheckedExecution.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.success

/-- info: 'Navier.SourceProofs.CheckedExecution.checked_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.checked_ordinary

/-- info: 'Navier.SourceProofs.CheckedExecution.checked_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.checked_returns

/-- info: 'Navier.SourceProofs.CheckedExecution.certifiedExecute_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.certifiedExecute_erases

/-- info: 'Navier.SourceProofs.CheckedExecution.certifiedExecute_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.certifiedExecute_ordinary

/-- info: 'Navier.SourceProofs.CheckedExecution.success_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.success_trace

/-- info: 'Navier.SourceProofs.CheckedExecution.success_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedExecution.success_spec
