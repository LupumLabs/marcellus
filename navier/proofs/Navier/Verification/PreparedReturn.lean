import Navier.Preparation
import Navier.Verification.CertifiedReturn

/-!
Retain preparation's actual backward function through evidence attachment and
commit. These are compositions of generated calls, not a new Rust caller or
an interpretation of the numerical builder.
-/

namespace Navier.Verification.PreparedReturn

open Aeneas Aeneas.Std
open NavierSource.hybrid
open Navier.Verification.OperationalReturn
open Navier.Verification.CertifiedReturn

abbrev Backward (X Report E : Type) :=
  Navier.SourceProofs.Preparation.PreparedResult X Report E → X × DelayBudget

structure Prepared (X Report E : Type) where
  delay : PreparedDelay X Report
  back : Backward X Report E

structure Refused (X Report E : Type) where
  error : preparation.PreparationError E
  back : Backward X Report E

variable {X Report E Builder : Type}

def Prepared.cancel (prepared : Prepared X Report E) : X × DelayBudget :=
  prepared.back (.Ok prepared.delay)

def Refused.owner (refused : Refused X Report E) : X × DelayBudget :=
  refused.back (.Err refused.error)

abbrev RawReturn (X Report E : Type) :=
  Navier.SourceProofs.Preparation.PreparedResult X Report E × Backward X Report E

def split (result : Result (RawReturn X Report E)) :
    MinervaExtract.ResultModel.Dependent.Computation (Prepared X Report E) (Refused X Report E) :=
  match result with
  | .ok (.Ok delay, back) => .ok (.Ok ⟨delay, back⟩)
  | .ok (.Err error, back) => .ok (.Err ⟨error, back⟩)
  | .fail error => .fail error
  | .div => .div

def join
    (result : MinervaExtract.ResultModel.Dependent.Computation
      (Prepared X Report E) (Refused X Report E)) : Result (RawReturn X Report E) :=
  match result with
  | .ok (.Ok prepared) => .ok (.Ok prepared.delay, prepared.back)
  | .ok (.Err refused) => .ok (.Err refused.error, refused.back)
  | .fail error => .fail error
  | .div => .div

theorem join_split (result : Result (RawReturn X Report E)) : join (split result) = result := by
  cases result with
  | ok pair => rcases pair with ⟨result, back⟩; cases result <;> rfl
  | fail _ => rfl
  | div => rfl

theorem split_join
    (result : MinervaExtract.ResultModel.Dependent.Computation
      (Prepared X Report E) (Refused X Report E)) : split (join result) = result := by
  cases result with
  | ok result => cases result <;> rfl
  | fail _ => rfl
  | div => rfl

theorem split_success (result : Result (RawReturn X Report E)) (prepared : Prepared X Report E) :
    split result = .ok (.Ok prepared) ↔ result = .ok (.Ok prepared.delay, prepared.back) := by
  constructor
  · intro actual
    have raw := congrArg join actual
    rw [join_split] at raw
    exact raw
  · intro actual
    rw [actual]
    rfl

/-- The backward function retains the charged parent budget beyond the prepared borrow. -/
structure Admitted (state : X) (budget : DelayBudget) (prepared : Prepared X Report E) : Prop where
  source : prepared.delay.state = state
  allowance : prepared.delay.remaining = budget.accepted
  available : 0 < prepared.delay.remaining.val
  attempts : prepared.cancel.2.attempts.val + 1 = budget.attempts.val
  accepted : prepared.cancel.2.accepted = budget.accepted
  backward : prepared.back = Navier.SourceProofs.Preparation.restore state prepared.cancel.2

theorem Admitted.cancel_spec {state : X} {budget : DelayBudget} {prepared : Prepared X Report E}
    (admission : Admitted state budget prepared) :
    prepared.cancel.1 = state ∧
    prepared.cancel.2.attempts.val + 1 = budget.attempts.val ∧
    prepared.cancel.2.accepted = budget.accepted := by
  refine ⟨?_, admission.attempts, admission.accepted⟩
  change (prepared.back (.Ok prepared.delay)).1 = state
  rw [admission.backward]
  exact admission.source

variable (call : core.ops.function.FnOnce Builder X (core.result.Result (X × Report) E))
  (state : X) (budget : DelayBudget) (build : Builder)

def prepare := split (preparation.prepare_delay call state budget build)

theorem admitted (prepared : Prepared X Report E)
    (actual : prepare call state budget build = .ok (.Ok prepared)) :
    Admitted state budget prepared := by
  have raw := (split_success _ prepared).mp actual
  by_cases emptyAccepted : budget.accepted = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_delays call state budget build emptyAccepted] at raw
    cases raw
  by_cases emptyAttempts : budget.attempts = 0#u64
  · rw [Navier.SourceProofs.Preparation.no_attempts call state budget build
      emptyAccepted emptyAttempts] at raw
    cases raw
  have accepted : 0 < budget.accepted.val := by scalar_tac
  have attempts : 0 < budget.attempts.val := by scalar_tac
  cases built : call.call_once build state with
  | fail error =>
    rw [Navier.SourceProofs.Preparation.build_failure call state budget build
      accepted attempts error built] at raw
    cases raw
  | div =>
    rw [Navier.SourceProofs.Preparation.build_divergence call state budget build
      accepted attempts built] at raw
    cases raw
  | ok result =>
    cases result with
    | Err error =>
      obtain ⟨work, _, source⟩ := Navier.SourceProofs.Preparation.build_refusal
        call state budget build accepted attempts error built
      rw [source] at raw
      cases raw
    | Ok pair =>
      rcases pair with ⟨candidate, receipt⟩
      obtain ⟨work, count, source⟩ := Navier.SourceProofs.Preparation.build_success
        call state budget build accepted attempts candidate receipt built
      rw [source] at raw
      rcases prepared with ⟨delay, back⟩
      cases Result.ok.inj raw
      exact ⟨rfl, rfl, accepted, count, rfl, rfl⟩

def certifiedPrepare :=
  MinervaExtract.ResultModel.Dependent.certify (Admitted state budget)
    (prepare call state budget build) (admitted call state budget build)

theorem certifiedPrepare_erases :
    join (MinervaExtract.ResultModel.Dependent.chain (certifiedPrepare call state budget build)
      (fun prepared => .ok (.Ok prepared.val))) =
      preparation.prepare_delay call state budget build := by
  rw [certifiedPrepare, MinervaExtract.ResultModel.Dependent.certify_erases]
  exact join_split _

structure Committed (state : X) (budget : DelayBudget) (Report E : Type) where
  preparation : {prepared : Prepared X Report E // Admitted state budget prepared}
  installation : Sigma (Installed preparation.val.delay)

def Committed.owner (committed : Committed state budget Report E) : X × DelayBudget :=
  committed.preparation.val.back (.Ok committed.installation.1.state.val)

def finish (prepared : {prepared : Prepared X Report E // Admitted state budget prepared}) :
    MinervaExtract.ResultModel.Dependent.Computation (Committed state budget Report E)
      (Refused X Report E) := do
  let installed ← certifiedCommit prepared.val.delay prepared.property.available
  match installed with
  | .Ok installation => .ok (.Ok ⟨prepared, installation⟩)
  | .Err refusal => nomatch refusal.value

def execute :=
  MinervaExtract.ResultModel.Dependent.chain (certifiedPrepare call state budget build)
    (finish state budget)

theorem finish_returns
    (prepared : {prepared : Prepared X Report E // Admitted state budget prepared}) :
    ∃ installation, finish state budget prepared = .ok (.Ok ⟨prepared, installation⟩) := by
  obtain ⟨remaining, _, source⟩ :=
    commit_returns_installed_candidate prepared.val.delay prepared.property.available
  have certified := Joint.enrich_return (commit prepared.val.delay)
    (Installed prepared.val.delay) (installed prepared.val.delay prepared.property.available) _ source
  exact ⟨_, by simp only [finish, certifiedCommit, certified, bind_tc_ok]; rfl⟩

/-- Restoration uses the installed record while keeping the actual successful preparation. -/
theorem Committed.owner_spec (committed : Committed state budget Report E) :
    committed.owner.1 = committed.preparation.val.delay.candidate ∧
    committed.owner.2.attempts.val + 1 = budget.attempts.val ∧
    committed.owner.2.accepted.val + 1 = budget.accepted.val := by
  have installed := committed.installation.2
  have admission := committed.preparation.property
  have stateEq := congrArg (fun output => output.2.state) installed.output
  have remainingEq := committed.installation.1.state.property
  unfold Committed.owner
  rw [admission.backward]
  change committed.installation.1.state.val.state = _ ∧ _
  refine ⟨stateEq, admission.attempts, ?_⟩
  change committed.installation.1.state.val.remaining.val + 1 = budget.accepted.val
  rw [remainingEq, ← admission.allowance]
  exact installed.allowance

theorem Committed.transfers (committed : Committed state budget Report E)
    (predicate : X → X → Report → Prop)
    (accepted : predicate state committed.preparation.val.delay.candidate
      committed.preparation.val.delay.acceptance) :
    predicate state committed.owner.1 committed.installation.1.value.2 := by
  have receipt := congrArg (fun output => output.1.2) committed.installation.2.output
  rw [committed.owner_spec.1, receipt]
  exact accepted

abbrev Execution (X Report E : Type) :=
  Prepared X Report E × ((X × Report) × PreparedDelay X Report)

def Committed.erase (committed : Committed state budget Report E) : Execution X Report E :=
  (committed.preparation.val, (committed.installation.1.value, committed.installation.1.state.val))

def sourceFinish (prepared : Prepared X Report E) :
    MinervaExtract.ResultModel.Dependent.Computation (Execution X Report E) (Refused X Report E) := do
  let returned ← commit_delay_extraction_root prepared.delay
  .ok (.Ok (prepared, returned))

theorem finish_erases
    (prepared : {prepared : Prepared X Report E // Admitted state budget prepared}) :
    MinervaExtract.ResultModel.Dependent.chain (finish state budget prepared)
      (fun committed => .ok (.Ok committed.erase)) = sourceFinish prepared.val := by
  unfold sourceFinish
  rw [← certifiedCommit_erases_source prepared.val.delay prepared.property.available]
  unfold finish
  cases actual : certifiedCommit prepared.val.delay prepared.property.available with
  | fail error => rfl
  | div => rfl
  | ok result =>
    cases result with
    | Ok installed => rfl
    | Err refusal => exact Empty.elim refusal.value

/-- The reference is a Lean composition of the two actual generated calls. -/
def sourceExecute :=
  MinervaExtract.ResultModel.Dependent.chain (prepare call state budget build) sourceFinish

theorem execute_erases :
    MinervaExtract.ResultModel.Dependent.chain (execute call state budget build)
      (fun committed => .ok (.Ok committed.erase)) = sourceExecute call state budget build := by
  unfold execute sourceExecute
  rw [MinervaExtract.ResultModel.Dependent.chain_assoc]
  simp only [finish_erases]
  exact MinervaExtract.ResultModel.Dependent.chain_certify (Admitted state budget)
    (prepare call state budget build) (admitted call state budget build)
    (fun prepared => sourceFinish prepared.val) sourceFinish (fun _ => rfl)

private theorem certify_refusal {A B F : Type} (predicate : A → Prop)
    (first : MinervaExtract.ResultModel.Dependent.Computation A F)
    (sound : ∀ value, first = .ok (.Ok value) → predicate value)
    (next : {value // predicate value} → MinervaExtract.ResultModel.Dependent.Computation B F)
    (error : F) (refused : first = .ok (.Err error)) :
    MinervaExtract.ResultModel.Dependent.chain
      (MinervaExtract.ResultModel.Dependent.certify predicate first sound) next =
      .ok (.Err error) := by
  subst first
  rfl

private theorem certify_failure {A B F : Type} (predicate : A → Prop)
    (first : MinervaExtract.ResultModel.Dependent.Computation A F)
    (sound : ∀ value, first = .ok (.Ok value) → predicate value)
    (next : {value // predicate value} → MinervaExtract.ResultModel.Dependent.Computation B F)
    (error : Aeneas.Std.Error) (failed : first = .fail error) :
    MinervaExtract.ResultModel.Dependent.chain
      (MinervaExtract.ResultModel.Dependent.certify predicate first sound) next = .fail error := by
  subst first
  rfl

private theorem certify_divergence {A B F : Type} (predicate : A → Prop)
    (first : MinervaExtract.ResultModel.Dependent.Computation A F)
    (sound : ∀ value, first = .ok (.Ok value) → predicate value)
    (next : {value // predicate value} → MinervaExtract.ResultModel.Dependent.Computation B F)
    (diverged : first = .div) :
    MinervaExtract.ResultModel.Dependent.chain
      (MinervaExtract.ResultModel.Dependent.certify predicate first sound) next = .div := by
  subst first
  rfl

theorem execute_budget_refusal (empty : budget.accepted = 0#u64) :
    execute call state budget build = .ok (.Err ⟨.Budget .Delays, fun _ => (state, budget)⟩) := by
  apply certify_refusal
  rw [prepare, Navier.SourceProofs.Preparation.no_delays call state budget build empty]
  rfl

theorem execute_attempts_refusal (available : budget.accepted ≠ 0#u64)
    (empty : budget.attempts = 0#u64) :
    execute call state budget build = .ok (.Err ⟨.Budget .Attempts, fun _ => (state, budget)⟩) := by
  apply certify_refusal
  rw [prepare, Navier.SourceProofs.Preparation.no_attempts call state budget build available empty]
  rfl

theorem execute_build_refusal (accepted : 0 < budget.accepted.val)
    (attempts : 0 < budget.attempts.val) (error : E)
    (refused : call.call_once build state = .ok (.Err error)) :
    ∃ work : U64, work.val + 1 = budget.attempts.val ∧
      execute call state budget build =
        .ok (.Err ⟨.Build error, fun _ => (state, {budget with attempts := work})⟩) := by
  obtain ⟨work, count, source⟩ := Navier.SourceProofs.Preparation.build_refusal
    call state budget build accepted attempts error refused
  refine ⟨work, count, ?_⟩
  apply certify_refusal
  rw [prepare, source]
  rfl

theorem execute_build_failure (accepted : 0 < budget.accepted.val)
    (attempts : 0 < budget.attempts.val) (error : Aeneas.Std.Error)
    (failed : call.call_once build state = .fail error) :
    execute call state budget build = .fail error := by
  apply certify_failure
  rw [prepare, Navier.SourceProofs.Preparation.build_failure
    call state budget build accepted attempts error failed]
  rfl

theorem execute_build_divergence (accepted : 0 < budget.accepted.val)
    (attempts : 0 < budget.attempts.val) (diverged : call.call_once build state = .div) :
    execute call state budget build = .div := by
  apply certify_divergence
  rw [prepare, Navier.SourceProofs.Preparation.build_divergence
    call state budget build accepted attempts diverged]
  rfl

theorem execute_success (accepted : 0 < budget.accepted.val)
    (attempts : 0 < budget.attempts.val) (candidate : X) (receipt : Report)
    (built : call.call_once build state = .ok (.Ok (candidate, receipt))) :
    ∃ committed, execute call state budget build = .ok (.Ok committed) ∧
      committed.preparation.val.delay.candidate = candidate ∧
      committed.preparation.val.delay.acceptance = receipt := by
  obtain ⟨work, _, source⟩ := Navier.SourceProofs.Preparation.build_success
    call state budget build accepted attempts candidate receipt built
  let returned : Prepared X Report E :=
    ⟨⟨state, budget.accepted, candidate, receipt⟩,
      Navier.SourceProofs.Preparation.restore state {budget with attempts := work}⟩
  have actual : prepare call state budget build = .ok (.Ok returned) := by
    rw [prepare, source]
    rfl
  let checked : {prepared // Admitted state budget prepared} :=
    ⟨returned, admitted call state budget build returned actual⟩
  have certified : certifiedPrepare call state budget build = .ok (.Ok checked) :=
    (MinervaExtract.ResultModel.Dependent.certify_success (Admitted state budget)
      (prepare call state budget build) (admitted call state budget build) checked).mpr actual
  obtain ⟨installation, finished⟩ := finish_returns state budget checked
  refine ⟨⟨checked, installation⟩, ?_, rfl, rfl⟩
  simp only [execute, certified, MinervaExtract.ResultModel.Dependent.chain, finished]

end Navier.Verification.PreparedReturn

/-- info: 'Navier.Verification.PreparedReturn.join_split' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.join_split

/-- info: 'Navier.Verification.PreparedReturn.split_join' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.split_join

/-- info: 'Navier.Verification.PreparedReturn.split_success' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.split_success

/-- info: 'Navier.Verification.PreparedReturn.Admitted.cancel_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.Admitted.cancel_spec

/-- info: 'Navier.Verification.PreparedReturn.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.admitted

/-- info: 'Navier.Verification.PreparedReturn.certifiedPrepare_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.certifiedPrepare_erases

/-- info: 'Navier.Verification.PreparedReturn.finish_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.finish_returns

/-- info: 'Navier.Verification.PreparedReturn.Committed.owner_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.Committed.owner_spec

/-- info: 'Navier.Verification.PreparedReturn.Committed.transfers' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.Committed.transfers

/-- info: 'Navier.Verification.PreparedReturn.finish_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.finish_erases

/-- info: 'Navier.Verification.PreparedReturn.execute_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_erases

/-- info: 'Navier.Verification.PreparedReturn.execute_budget_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_budget_refusal

/-- info: 'Navier.Verification.PreparedReturn.execute_build_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_build_refusal

/-- info: 'Navier.Verification.PreparedReturn.execute_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_success

/-- info: 'Navier.Verification.PreparedReturn.execute_attempts_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_attempts_refusal

/-- info: 'Navier.Verification.PreparedReturn.execute_build_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_build_failure

/-- info: 'Navier.Verification.PreparedReturn.execute_build_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PreparedReturn.execute_build_divergence
