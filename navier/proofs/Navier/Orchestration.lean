import Navier.Promotion
import Navier.Preparation

/-!
The checked caller retains both budgets and the actual owner-restoration function.
Preflight and numerical outcomes are premises; neither callback is modeled here.
-/

namespace Navier.SourceProofs.Orchestration

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

variable {Builder E Preflight Build : Type}

abbrev PreparedResult (E : Type) :=
  core.result.Result (PreparedDelay State InventoryAcceptance) (delay.CheckedPreparationError E)
abbrev RawReturn (E : Type) :=
  PreparedResult E × (PreparedResult E → State × DelayBudget) × InventoryBudget

def restore (state : State) (budget : DelayBudget) (result : PreparedResult E) : State × DelayBudget :=
  match result with
  | .Ok prepared => (prepared.state, { budget with accepted := prepared.remaining })
  | .Err _ => (state, budget)

variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (state : State) (budget : DelayBudget) (cells : Usize) (policy : InventoryPolicy)
  (checks : InventoryBudget) (preflight : Preflight) (build : Build)

abbrev numerical :=
  delay.prepare_checked_delay.closure.Insts.CoreOpsFunctionFnOnceTupleSharedStateResultPairStateAcceptanceE pre num

theorem shape_refusal (mismatch : policy.cells ≠ cells) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err (.Inventory (.Shape .Source policy.cells cells)), fun _ => (state, budget), checks) := by
  have different : policy.cells.val ≠ cells.val := by scalar_tac
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, different]

theorem preflight_refusal (shape : policy.cells = cells) (error : E)
    (refused : pre.call_once preflight state = ok (.Err error)) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err (.Preflight error), fun _ => (state, budget), checks) := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, refused]

theorem preflight_failure (shape : policy.cells = cells) (error : Aeneas.Std.Error)
    (failed : pre.call_once preflight state = .fail error) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .fail error := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, failed]

theorem preflight_divergence (shape : policy.cells = cells)
    (diverged : pre.call_once preflight state = .div) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .div := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, diverged]

variable (shape : policy.cells = cells) (builder : Builder)
  (ready : pre.call_once preflight state = ok (.Ok builder))

include shape ready

theorem no_delays (empty : budget.accepted = 0#u64) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err (.Preparation (.Budget .Delays)), fun _ => (state, budget), checks) := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready,
    Preparation.no_delays (numerical pre num) state budget (build, builder) empty]

theorem no_attempts (available : budget.accepted ≠ 0#u64) (empty : budget.attempts = 0#u64) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
      ok (.Err (.Preparation (.Budget .Attempts)), fun _ => (state, budget), checks) := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready,
    Preparation.no_attempts (numerical pre num) state budget (build, builder) available empty]

variable (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val)

include accepted attempts

theorem build_refusal (error : E)
    (refused : num.call_once build (builder, state) = ok (.Err error)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
        ok (.Err (.Preparation (.Build error)), fun _ => (state, {budget with attempts := work}), checks) := by
  obtain ⟨work, count, prepared⟩ := Preparation.build_refusal (numerical pre num) state budget
    (build, builder) accepted attempts error refused
  exact ⟨work, count, by simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready, prepared]⟩

theorem build_failure (error : Aeneas.Std.Error)
    (failed : num.call_once build (builder, state) = .fail error) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .fail error := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready,
    Preparation.build_failure (numerical pre num) state budget (build, builder) accepted attempts error failed]

theorem build_divergence (diverged : num.call_once build (builder, state) = .div) :
    delay.prepare_checked_delay pre num state budget cells policy checks preflight build = .div := by
  simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready,
    Preparation.build_divergence (numerical pre num) state budget (build, builder) accepted attempts diverged]

variable (candidate : State) (measured : Acceptance)
  (built : num.call_once build (builder, state) = ok (.Ok (candidate, measured)))

include built

theorem inventory_refusal (error : InventoryError) (returned : InventoryBudget)
    (refused : delay.check_candidate state candidate measured policy checks = ok (.Err error, returned)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
        ok (.Err (.Inventory error), fun _ => (state, {budget with attempts := work}), returned) := by
  obtain ⟨work, count, prepared⟩ := Preparation.build_success (numerical pre num) state budget
    (build, builder) accepted attempts candidate measured built
  have promoted := Promotion.check_refusal ⟨state, budget.accepted, candidate, measured⟩ policy checks returned error refused
  exact ⟨work, count, by simp [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, ready,
    prepared, promoted, Preparation.restore]⟩

theorem inventory_success (installed : State) (receipt : InventoryAcceptance) (returned : InventoryBudget)
    (checked : delay.check_candidate state candidate measured policy checks = ok (.Ok (installed, receipt), returned)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      delay.prepare_checked_delay pre num state budget cells policy checks preflight build =
        ok (.Ok ⟨state, budget.accepted, installed, receipt⟩,
          restore state {budget with attempts := work}, returned) := by
  obtain ⟨work, count, prepared⟩ := Preparation.build_success (numerical pre num) state budget
    (build, builder) accepted attempts candidate measured built
  have promoted := Promotion.check_success ⟨state, budget.accepted, candidate, measured⟩ policy checks returned
    installed receipt checked
  refine ⟨work, count, ?_⟩
  simp! only [delay.prepare_checked_delay, InventoryPolicy.impl.cells, shape, bne_self_eq_false,
    bind_tc_ok, Bool.false_eq_true, ↓reduceIte, ready, prepared, promoted]
  congr 3
  funext result
  cases result with
  | Ok value => cases value; rfl
  | Err _ => rfl

end Navier.SourceProofs.Orchestration

namespace Navier.SourceProofs.Orchestration

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (state : State) (budget : DelayBudget) (cells : Usize) (policy : Policy.AdmittedPolicy)
  (checks : InventoryBudget) (preflight : Preflight) (build : Build)

def OrdinaryInputs : Prop :=
  policy.val.cells ≠ cells ∨
    ∃ decision, pre.call_once preflight state = ok decision ∧
      match decision with
      | .Err _ => True
      | .Ok builder => budget.accepted = 0#u64 ∨ budget.attempts = 0#u64 ∨
          ∃ returned, num.call_once build (builder, state) = ok returned

theorem ordinary_outcome_iff :
    (∃ returned, delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build = ok returned) ↔
      OrdinaryInputs pre num state budget cells policy preflight build := by
  by_cases shape : policy.val.cells = cells
  · cases ready : pre.call_once preflight state with
    | fail error =>
      simp [OrdinaryInputs, shape, ready,
        preflight_failure pre num state budget cells policy.val checks preflight build shape error ready]
    | div =>
      simp [OrdinaryInputs, shape, ready,
        preflight_divergence pre num state budget cells policy.val checks preflight build shape ready]
    | ok decision =>
      cases decision with
      | Err error =>
        simp [OrdinaryInputs, shape, ready,
          preflight_refusal pre num state budget cells policy.val checks preflight build shape error ready]
      | Ok builder =>
        by_cases empty : budget.accepted = 0#u64
        · simp [OrdinaryInputs, shape, ready, empty,
            no_delays pre num state budget cells policy.val checks preflight build shape builder ready empty]
        by_cases noWork : budget.attempts = 0#u64
        · simp [OrdinaryInputs, shape, ready, noWork,
            no_attempts pre num state budget cells policy.val checks preflight build shape builder ready empty noWork]
        have accepted : 0 < budget.accepted.val := by scalar_tac
        have attempts : 0 < budget.attempts.val := by scalar_tac
        cases built : num.call_once build (builder, state) with
        | fail error =>
          simp [OrdinaryInputs, shape, ready, empty, noWork, built,
            build_failure pre num state budget cells policy.val checks preflight build shape builder ready
              accepted attempts error built]
        | div =>
          simp [OrdinaryInputs, shape, ready, empty, noWork, built,
            build_divergence pre num state budget cells policy.val checks preflight build shape builder ready
              accepted attempts built]
        | ok result =>
          cases result with
          | Err error =>
            obtain ⟨_, _, actual⟩ := build_refusal pre num state budget cells policy.val checks preflight build
              shape builder ready accepted attempts error built
            simp [OrdinaryInputs, shape, ready, built, actual]
          | Ok pair =>
            rcases pair with ⟨candidate, measured⟩
            obtain ⟨⟨result, returned⟩, checked, _⟩ := Construction.check_ordinary policy state candidate measured checks
            cases result with
            | Err error =>
              obtain ⟨_, _, actual⟩ := inventory_refusal pre num state budget cells policy.val checks preflight build
                shape builder ready accepted attempts candidate measured built error returned checked
              simp [OrdinaryInputs, shape, ready, built, actual]
            | Ok pair =>
              rcases pair with ⟨installed, receipt⟩
              obtain ⟨_, _, actual⟩ := inventory_success pre num state budget cells policy.val checks preflight build
                shape builder ready accepted attempts candidate measured built installed receipt returned checked
              simp [OrdinaryInputs, shape, ready, built, actual]
  · simp [OrdinaryInputs, shape, shape_refusal pre num state budget cells policy.val checks preflight build shape]

/-- The checked branch includes the actual restoration function, not just its output at cancellation. -/
def Checked (state : State) (budget : DelayBudget) (policy : InventoryPolicy) (checks : InventoryBudget)
    (candidate : State) (measured : Acceptance) (work : U64) (returned : RawReturn E) : Prop :=
  work.val + 1 = budget.attempts.val ∧
    match returned.1 with
    | .Ok prepared => prepared.state = state ∧ prepared.remaining = budget.accepted ∧
        returned.2.1 = restore state {budget with attempts := work} ∧
        Construction.Checked policy state candidate measured checks
          (.Ok (prepared.candidate, prepared.acceptance), returned.2.2)
    | .Err error => ∃ refusal, error = .Inventory refusal ∧
        returned.2.1 = (fun _ => (state, {budget with attempts := work})) ∧
        Construction.Checked policy state candidate measured checks (.Err refusal, returned.2.2)

variable (shape : policy.val.cells = cells) (builder : Builder)
  (ready : pre.call_once preflight state = ok (.Ok builder))
  (accepted : 0 < budget.accepted.val) (attempts : 0 < budget.attempts.val)
  (candidate : State) (measured : Acceptance)
  (built : num.call_once build (builder, state) = ok (.Ok (candidate, measured)))

include shape ready accepted attempts built

theorem checked_ordinary :
    ∃ work returned, delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build = ok returned ∧
      Checked state budget policy.val checks candidate measured work returned := by
  obtain ⟨⟨result, returned⟩, checked, evidence⟩ := Construction.check_ordinary policy state candidate measured checks
  cases result with
  | Err error =>
    obtain ⟨work, count, actual⟩ := inventory_refusal pre num state budget cells policy.val checks preflight build
      shape builder ready accepted attempts candidate measured built error returned checked
    exact ⟨work, _, actual, count, error, rfl, rfl, evidence⟩
  | Ok pair =>
    rcases pair with ⟨installed, receipt⟩
    obtain ⟨work, count, actual⟩ := inventory_success pre num state budget cells policy.val checks preflight build
      shape builder ready accepted attempts candidate measured built installed receipt returned checked
    exact ⟨work, _, actual, count, rfl, rfl, rfl, evidence⟩

theorem checked_returns (returned : RawReturn E)
    (actual : delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build = ok returned) :
    ∃ work, Checked state budget policy.val checks candidate measured work returned := by
  obtain ⟨work, result, equation, checked⟩ := checked_ordinary pre num state budget cells policy checks preflight build
    shape builder ready accepted attempts candidate measured built
  rw [actual] at equation
  cases equation
  exact ⟨work, checked⟩

/-- Dropping either ordinary branch restores the source and retains all admitted work. -/
theorem cancel_restores (returned : RawReturn E)
    (actual : delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build = ok returned) :
    (returned.2.1 returned.1).1 = state ∧
      (returned.2.1 returned.1).2.attempts.val + 1 = budget.attempts.val ∧
      (returned.2.1 returned.1).2.accepted = budget.accepted ∧
      returned.2.2.remaining.val = checks.remaining.val - 1 := by
  obtain ⟨work, count, checked⟩ := checked_returns pre num state budget cells policy checks preflight build
    shape builder ready accepted attempts candidate measured built returned actual
  rcases returned with ⟨result, back, returned⟩
  cases result with
  | Ok prepared =>
    obtain ⟨source, allowance, restored, evidence⟩ := checked
    have charged := (Construction.Checked.success policy state candidate prepared.candidate measured
      checks returned prepared.acceptance evidence).2.2.1
    dsimp only at restored
    subst back
    exact ⟨source, count, allowance, by
      change returned.remaining.val = checks.remaining.val - 1
      omega⟩
  | Err error =>
    obtain ⟨refusal, _, restored, evidence⟩ := checked
    have classification := Construction.Checked.refusal policy state candidate measured checks returned refusal evidence
    dsimp only at restored
    subst back
    refine ⟨rfl, count, rfl, ?_⟩
    rcases classification with ⟨empty, _, same⟩ | ⟨charged, _⟩
    · simp [same, empty]
    · change returned.remaining.val = checks.remaining.val - 1
      omega

abbrev CertifiedOutcome :=
  { returned : RawReturn E // ∃ work, Checked state budget policy.val checks candidate measured work returned }

noncomputable def certifiedPrepare :
    Result (CertifiedOutcome (E := E) state budget policy checks candidate measured) :=
  match actual : delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build with
  | .ok returned => ok ⟨returned, checked_returns pre num state budget cells policy checks preflight build
      shape builder ready accepted attempts candidate measured built returned actual⟩
  | .fail error => .fail error
  | .div => .div

theorem certifiedPrepare_erases :
    (do
      let returned ← certifiedPrepare pre num state budget cells policy checks preflight build
        shape builder ready accepted attempts candidate measured built
      ok returned.val) = delay.prepare_checked_delay pre num state budget cells policy.val checks preflight build := by
  unfold certifiedPrepare
  split <;> simp_all

theorem certifiedPrepare_ordinary :
    ∃ returned, certifiedPrepare pre num state budget cells policy checks preflight build
      shape builder ready accepted attempts candidate measured built = ok returned := by
  obtain ⟨work, returned, actual, _⟩ := checked_ordinary pre num state budget cells policy checks preflight build
    shape builder ready accepted attempts candidate measured built
  unfold certifiedPrepare
  split <;> simp_all

end Navier.SourceProofs.Orchestration

/-- info: 'Navier.SourceProofs.Orchestration.shape_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.shape_refusal

/-- info: 'Navier.SourceProofs.Orchestration.preflight_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.preflight_refusal

/-- info: 'Navier.SourceProofs.Orchestration.preflight_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.preflight_failure

/-- info: 'Navier.SourceProofs.Orchestration.preflight_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.preflight_divergence

/-- info: 'Navier.SourceProofs.Orchestration.no_delays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.no_delays

/-- info: 'Navier.SourceProofs.Orchestration.no_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.no_attempts

/-- info: 'Navier.SourceProofs.Orchestration.build_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.build_refusal

/-- info: 'Navier.SourceProofs.Orchestration.build_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.build_failure

/-- info: 'Navier.SourceProofs.Orchestration.build_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.build_divergence

/-- info: 'Navier.SourceProofs.Orchestration.inventory_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.inventory_refusal

/-- info: 'Navier.SourceProofs.Orchestration.inventory_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.inventory_success

/-- info: 'Navier.SourceProofs.Orchestration.ordinary_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.ordinary_outcome_iff

/-- info: 'Navier.SourceProofs.Orchestration.checked_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.checked_ordinary

/-- info: 'Navier.SourceProofs.Orchestration.checked_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.checked_returns

/-- info: 'Navier.SourceProofs.Orchestration.cancel_restores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.cancel_restores

/-- info: 'Navier.SourceProofs.Orchestration.certifiedPrepare_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.certifiedPrepare_erases

/-- info: 'Navier.SourceProofs.Orchestration.certifiedPrepare_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Orchestration.certifiedPrepare_ordinary
