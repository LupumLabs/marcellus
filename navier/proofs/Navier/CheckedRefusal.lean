import Navier.CheckedExecution

/-! Every ordinary checked refusal preserves the committed state and accounts for reached work. -/

namespace Navier.SourceProofs.CheckedRefusal

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

inductive Charge where
  | none
  | attempt
  | checked
deriving DecidableEq

def Charge.attempts : Charge → Nat
  | .none => 0
  | .attempt | .checked => 1

def Charge.checks : Charge → Nat
  | .none | .attempt => 0
  | .checked => 1

/-- Inventory errors can arise before provider admission or after numerical construction. -/
def charge {E : Type} (cells : Usize) (policy : InventoryPolicy) (checks : InventoryBudget) :
    delay.CheckedPreparationError E → Charge
  | .Preflight _ | .Preparation (.Budget _) => .none
  | .Preparation (.Build _) => .attempt
  | .Inventory _ =>
    if policy.cells = cells then
      if checks.remaining = 0#u64 then .attempt else .checked
    else .none

structure Frame {E : Type} (state : State) (budget : DelayBudget) (cells : Usize)
    (policy : InventoryPolicy) (checks : InventoryBudget) (error : delay.CheckedPreparationError E)
    (owner : State) (remaining : DelayBudget) (left : InventoryBudget) : Prop where
  state : owner = state
  accepted : remaining.accepted = budget.accepted
  attempts : remaining.attempts.val + (charge cells policy checks error).attempts = budget.attempts.val
  checks : left.remaining.val + (charge cells policy checks error).checks = checks.remaining.val

variable {Builder E Preflight Build : Type}

/-- Actual refusal determines the frame without assuming callback success or totality. -/
theorem refusal_spec
    (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
    (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
    (state : State) (budget : DelayBudget) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (checks : InventoryBudget) (preflight : Preflight) (build : Build)
    (error : delay.CheckedPreparationError E) (owner : State) (remaining : DelayBudget) (left : InventoryBudget)
    (actual : delay.execute_checked_delay pre num state budget cells policy.val checks preflight build =
      ok (.Err error, owner, remaining, left)) :
    Frame state budget cells policy.val checks error owner remaining left := by
  by_cases shape : policy.val.cells = cells
  · cases ready : pre.call_once preflight state with
    | fail failure =>
      have impossible := CheckedExecution.failure pre num state budget cells policy.val checks preflight build failure
        (Orchestration.preflight_failure pre num state budget cells policy.val checks preflight build shape failure ready)
      rw [actual] at impossible
      cases impossible
    | div =>
      have impossible := CheckedExecution.divergence pre num state budget cells policy.val checks preflight build
        (Orchestration.preflight_divergence pre num state budget cells policy.val checks preflight build shape ready)
      rw [actual] at impossible
      cases impossible
    | ok decision =>
      cases decision with
      | Err refused =>
        have returned := CheckedExecution.refusal pre num state budget cells policy.val checks preflight build _ _ _
          (Orchestration.preflight_refusal pre num state budget cells policy.val checks preflight build shape refused ready)
        rw [actual] at returned
        cases returned
        exact ⟨rfl, rfl, by simp [charge, Charge.attempts], by simp [charge, Charge.checks]⟩
      | Ok builder =>
        by_cases empty : budget.accepted = 0#u64
        · have returned := CheckedExecution.refusal pre num state budget cells policy.val checks preflight build _ _ _
            (Orchestration.no_delays pre num state budget cells policy.val checks preflight build shape builder ready empty)
          rw [actual] at returned
          cases returned
          exact ⟨rfl, rfl, by simp [charge, Charge.attempts], by simp [charge, Charge.checks]⟩
        by_cases noWork : budget.attempts = 0#u64
        · have returned := CheckedExecution.refusal pre num state budget cells policy.val checks preflight build _ _ _
            (Orchestration.no_attempts pre num state budget cells policy.val checks preflight build
              shape builder ready empty noWork)
          rw [actual] at returned
          cases returned
          exact ⟨rfl, rfl, by simp [charge, Charge.attempts], by simp [charge, Charge.checks]⟩
        have accepted : 0 < budget.accepted.val := by scalar_tac
        have attempts : 0 < budget.attempts.val := by scalar_tac
        cases built : num.call_once build (builder, state) with
        | fail failure =>
          have impossible := CheckedExecution.failure pre num state budget cells policy.val checks preflight build failure
            (Orchestration.build_failure pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts failure built)
          rw [actual] at impossible
          cases impossible
        | div =>
          have impossible := CheckedExecution.divergence pre num state budget cells policy.val checks preflight build
            (Orchestration.build_divergence pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts built)
          rw [actual] at impossible
          cases impossible
        | ok result =>
          cases result with
          | Err refused =>
            obtain ⟨work, debit, prepared⟩ := Orchestration.build_refusal pre num state budget cells policy.val checks
              preflight build shape builder ready accepted attempts refused built
            have returned := CheckedExecution.refusal pre num state budget cells policy.val checks preflight build _ _ _ prepared
            rw [actual] at returned
            cases returned
            exact ⟨rfl, rfl, debit, by simp [charge, Charge.checks]⟩
          | Ok pair =>
            rcases pair with ⟨candidate, measured⟩
            obtain ⟨attemptDebit, same, allowance, refused, reason, exhausted | charged⟩ :=
              CheckedExecution.checked_returns pre num state budget cells policy checks preflight build
                shape builder ready accepted attempts candidate measured built _ actual
            · rcases exhausted with ⟨noChecks, _, unchanged⟩
              change left = checks at unchanged
              subst error
              exact ⟨same, allowance, by simpa [charge, shape, noChecks, Charge.attempts] using attemptDebit,
                by simp [charge, shape, noChecks, unchanged, Charge.checks]⟩
            · have available : checks.remaining ≠ 0#u64 := by
                have debit := charged.1
                scalar_tac
              subst error
              exact ⟨same, allowance, by simpa [charge, shape, available, Charge.attempts] using attemptDebit,
                by simpa [charge, shape, available, Charge.checks] using charged.1⟩
  · have returned := CheckedExecution.refusal pre num state budget cells policy.val checks preflight build _ _ _
      (Orchestration.shape_refusal pre num state budget cells policy.val checks preflight build shape)
    rw [actual] at returned
    cases returned
    exact ⟨rfl, rfl, by simp [charge, shape, Charge.attempts], by simp [charge, shape, Charge.checks]⟩

theorem Frame.work_bounds {state owner : State} {budget remaining : DelayBudget} {cells : Usize}
    {policy : InventoryPolicy} {checks left : InventoryBudget} {error : delay.CheckedPreparationError E}
    (frame : Frame state budget cells policy checks error owner remaining left) :
    remaining.attempts.val ≤ budget.attempts.val ∧ budget.attempts.val ≤ remaining.attempts.val + 1 ∧
    left.remaining.val ≤ checks.remaining.val ∧ checks.remaining.val ≤ left.remaining.val + 1 := by
  have attemptDebit := frame.attempts
  have checkDebit := frame.checks
  cases result : charge cells policy checks error <;>
    simp only [result, Charge.attempts, Charge.checks] at attemptDebit checkDebit <;> omega

end Navier.SourceProofs.CheckedRefusal

/-- info: 'Navier.SourceProofs.CheckedRefusal.refusal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedRefusal.refusal_spec

/-- info: 'Navier.SourceProofs.CheckedRefusal.Frame.work_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.CheckedRefusal.Frame.work_bounds
