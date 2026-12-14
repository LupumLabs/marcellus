import Navier.Caller
import Navier.Verification.PublicObservation
import Navier.Verification.CheckedHistory

/-! A source run retains public readouts and projects to the existing checked history. -/

namespace Navier.Verification.ObservedCaller

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs Caller

variable [PublicTypes] [PublicOperations]

def step (initial owner : Owner) (target : F64) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (observed : initial.1.model.cells = cells)
    (value : Value) (actual : call initial target policy.val = ok (.Ok value, owner)) :
    CheckedHistory.Step PublicExecution.Preflight PublicExecution.Build cells policy
      (PublicReturn.project initial) (PublicReturn.project owner) :=
  ⟨target, (initial.1.model, initial.1.initial_inventory, initial.1.tolerance), value, by
    have returned := PublicExecution.project_success initial.1 target policy.val
      initial.2 value owner.1 owner.2 actual
    simpa only [PublicExecution.inner, CheckedReturn.run, PublicReturn.project, observed] using returned⟩

theorem private_refusal (initial owner : Owner) (target : F64) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (observed : initial.1.model.cells = cells)
    (error : HybridError) (actual : call initial target policy.val = ok (.Err error, owner)) :
    ∃ cause, PublicError.label cause = error ∧
      CheckedReturn.run PublicExecution.Preflight PublicExecution.Build (PublicReturn.project initial) cells policy
        target (initial.1.model, initial.1.initial_inventory, initial.1.tolerance) =
        ok (.Err cause, PublicReturn.project owner) := by
  obtain ⟨cause, label, returned⟩ := PublicExecution.project_refusal initial.1 target policy.val
    initial.2 error owner.1 owner.2 actual
  exact ⟨cause, label, by
    simpa only [PublicExecution.inner, CheckedReturn.run, PublicReturn.project, observed] using returned⟩

noncomputable def interrupted (initial owner : Owner) (target : F64) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (observed : initial.1.model.cells = cells)
    (error : HybridError) (actual : call initial target policy.val = ok (.Err error, owner)) :
    { stopped : CheckedHistory.Interrupted PublicExecution.Preflight PublicExecution.Build cells policy
        (PublicReturn.project initial) (PublicReturn.project owner) // PublicError.label stopped.error = error } :=
  let existsCause := private_refusal initial owner target cells policy observed error actual
  let cause := Classical.choose existsCause
  let evidence := Classical.choose_spec existsCause
  ⟨⟨target, (initial.1.model, initial.1.initial_inventory, initial.1.tolerance), cause, evidence.2⟩, evidence.1⟩

structure History (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : Returned) : Type where
  execution : CheckedHistory.Execution PublicExecution.Preflight PublicExecution.Build initial.1.model.cells policy
    (PublicReturn.project initial) (PublicReturn.project returned.2)
  receipts : execution.values.map Prod.snd = Caller.receipts returned
  refusal : (match execution with
    | .returned _ => none
    | .stopped _ last => some (PublicError.label last.error)) = Caller.refusal returned

noncomputable def history {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {returned : Returned} (run : Run plan initial policy.val returned) : History initial policy returned := by
  let cells := initial.1.model.cells
  have observed : initial.1.model.cells = cells := rfl
  cases run with
  | @refused error owner first =>
    let stopped := interrupted initial owner plan.first cells policy observed error first
    exact ⟨.stopped (.nil _) stopped.1, rfl, congrArg some stopped.2⟩
  | @stopped value middle first stop =>
    let reached := step initial middle plan.first cells policy observed value first
    exact ⟨.returned (.cons reached (.nil _)), rfl, rfl⟩
  | @continued value middle second first ready next =>
    let reached := step initial middle plan.first cells policy observed value first
    have frame := PublicExecution.returned_frame initial.1 plan.first policy.val initial.2 (.Ok value, middle) first
    have observedMiddle : middle.1.model.cells = cells := by
      rw [frame.2.1]
    rcases second with ⟨decision, owner⟩
    cases decision with
    | Ok second =>
      let final := step middle owner (selected plan value.2 middle) cells policy observedMiddle second next
      exact ⟨.returned (.cons reached (.cons final (.nil _))), rfl, rfl⟩
    | Err error =>
      let stopped := interrupted middle owner (selected plan value.2 middle) cells policy observedMiddle error next
      exact ⟨.stopped (.cons reached (.nil _)) stopped.1, rfl, congrArg some stopped.2⟩

def History.charge {initial : Owner} {policy : Policy.AdmittedPolicy} {returned : Returned}
    (history : History initial policy returned) : CheckedRefusal.Charge :=
  match history.execution with
  | .returned _ => .none
  | .stopped (middle := middle) _ last => CheckedRefusal.charge initial.1.model.cells policy.val middle.2.2 last.error

theorem History.debits {initial : Owner} {policy : Policy.AdmittedPolicy} {returned : Returned}
    (history : History initial policy returned) :
    returned.2.1.budget.accepted.val + (Caller.receipts returned).length = initial.1.budget.accepted.val ∧
    returned.2.1.budget.attempts.val + (Caller.receipts returned).length + history.charge.attempts =
      initial.1.budget.attempts.val ∧
    returned.2.2.remaining.val + (Caller.receipts returned).length + history.charge.checks = initial.2.remaining.val := by
  rcases history with ⟨execution, receipts, refusal⟩
  have count := congrArg List.length receipts
  simp only [List.length_map] at count
  cases execution with
  | returned prior =>
    have debit := prior.debits
    simp only [CheckedHistory.Execution.values, CheckedHistory.History.values_length] at count
    rw [count] at debit
    simp only [History.charge, CheckedRefusal.Charge.attempts, CheckedRefusal.Charge.checks, Nat.add_zero]
    exact ⟨by simpa only [PublicReturn.project, History.charge] using debit.2.1,
      by simpa only [PublicReturn.project, History.charge] using debit.1, by simpa only [PublicReturn.project, History.charge] using debit.2.2⟩
  | stopped prior last =>
    have debit := CheckedHistory.Execution.stopped_frame prior last
    simp only [CheckedHistory.Execution.values, CheckedHistory.History.values_length] at count
    rw [count] at debit
    exact ⟨by simpa only [PublicReturn.project, History.charge] using debit.2.1,
      by simpa only [PublicReturn.project, History.charge] using debit.2.2.1, by simpa only [PublicReturn.project, History.charge] using debit.2.2.2⟩

structure Contact (initial : Owner) (policy : Policy.AdmittedPolicy) (value : Value) (owner : Owner) : Type where
  installed : PublicReturn.Installed initial policy (value, owner)
  allowances : PublicObservation.Reading .DelayAllowances ⟨(value, owner), installed⟩
  credit : PublicObservation.Reading .CheckerCredit ⟨(value, owner), installed⟩

noncomputable def contact (initial owner : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (value : Value) (actual : call initial target policy.val = ok (.Ok value, owner)) :
    Contact initial policy value owner :=
  let installed := Classical.choose ((PublicReturn.certifiedRun_success initial target policy value owner).mp actual)
  ⟨installed, PublicObservation.bind .DelayAllowances ⟨(value, owner), installed⟩,
    PublicObservation.bind .CheckerCredit ⟨(value, owner), installed⟩⟩

def Contact.witness {initial owner : Owner} {policy : Policy.AdmittedPolicy} {value : Value}
    (contact : Contact initial policy value owner) : PublicObservation.Witness initial policy :=
  ⟨(value, owner), contact.installed⟩

omit [PublicOperations] in
theorem Contact.permitted_eq {initial owner : Owner} {policy : Policy.AdmittedPolicy} {value : Value}
    (contact : Contact initial policy value owner) :
    (contact.allowances.val && contact.credit.val) = permitted value.2 owner := by
  have allowances := CheckedObservation.reading_agrees .DelayAllowances
    (PublicObservation.projectWitness contact.witness) contact.allowances
  have credit := CheckedObservation.reading_agrees .CheckerCredit
    (PublicObservation.projectWitness contact.witness) contact.credit
  exact congrArg₂ Bool.and allowances credit

omit [PublicOperations] in
theorem Contact.selected_eq {initial owner : Owner} {policy : Policy.AdmittedPolicy} {value : Value}
    (contact : Contact initial policy value owner) (plan : continuation.DelayPlan)
    (exact : PublicObservation.Reading .ExactInventory contact.witness) :
    (if exact.val then plan.exact else plan.inexact) = selected plan value.2 owner := by
  have label := CheckedObservation.reading_agrees .ExactInventory
    (PublicObservation.projectWitness contact.witness) exact
  change (if exact.val then plan.exact else plan.inexact) =
    if CheckedObservation.label .ExactInventory (PublicObservation.projectWitness contact.witness).1
      then plan.exact else plan.inexact
  rw [label]

def LocalEvidence (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : Decision × Owner) : Type :=
  match returned.1 with
  | .Ok value => PublicReturn.Installed initial policy (value, returned.2)
  | .Err error => PublicReturn.Refused initial policy (error, returned.2)

noncomputable def localEvidence (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (returned : Decision × Owner) (actual : call initial target policy.val = ok returned) :
    LocalEvidence initial policy returned := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Ok value => exact Classical.choose ((PublicReturn.certifiedRun_success initial target policy value owner).mp actual)
  | Err error => exact Classical.choose ((PublicReturn.certifiedRun_refusal initial target policy error owner).mp actual)

structure Followed (plan : continuation.DelayPlan) (initial : Owner) (policy : Policy.AdmittedPolicy)
    (value : Value) (middle : Owner) (second : Decision × Owner) : Type where
  contact : Contact initial policy value middle
  exact : PublicObservation.Reading .ExactInventory contact.witness
  ready : (contact.allowances.val && contact.credit.val) = true
  next : call middle (if exact.val then plan.exact else plan.inexact) policy.val = ok second
  result : LocalEvidence middle policy second

def Contacts {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {returned : Returned} : Run plan initial policy.val returned → Type
  | .refused (error := error) (owner := owner) _ => PublicReturn.Refused initial policy (error, owner)
  | .stopped (value := value) (middle := middle) _ _ =>
    { contact : Contact initial policy value middle // (contact.allowances.val && contact.credit.val) = false }
  | .continued (value := value) (middle := middle) (second := second) _ _ _ =>
    Followed plan initial policy value middle second

noncomputable def contacts {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {returned : Returned} (run : Run plan initial policy.val returned) : Contacts run := by
  cases run with
  | @refused error owner first =>
    exact localEvidence initial plan.first policy (.Err error, owner) first
  | @stopped value middle first stop =>
    let reached := contact initial middle plan.first policy value first
    exact ⟨reached, reached.permitted_eq.trans stop⟩
  | @continued value middle second first ready next =>
    let reached := contact initial middle plan.first policy value first
    let exact := PublicObservation.bind .ExactInventory reached.witness
    refine ⟨reached, exact, reached.permitted_eq.trans ready, ?_,
      localEvidence middle (selected plan value.2 middle) policy second next⟩
    rw [reached.selected_eq plan exact]
    exact next

structure Witness (plan : continuation.DelayPlan) (initial : Owner) (policy : Policy.AdmittedPolicy)
    (returned : Returned) : Type where
  source : Run plan initial policy.val returned
  contacts : Contacts source

noncomputable def certify {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {returned : Returned} (source : Run plan initial policy.val returned) : Witness plan initial policy returned :=
  ⟨source, contacts source⟩

noncomputable def Witness.history {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    {returned : Returned} (witness : Witness plan initial policy returned) : History initial policy returned :=
  ObservedCaller.history witness.source

abbrev Certified (plan : continuation.DelayPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) :=
  Result (Sigma (Witness plan initial policy))

noncomputable def run (plan : AdmittedPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) :
    Certified plan.val initial policy := do
  let returned ← Caller.observe plan.val initial policy.val
  ok ⟨returned.1, certify returned.2⟩

def erase {plan : continuation.DelayPlan} {initial : Owner} {policy : Policy.AdmittedPolicy}
    (result : Certified plan initial policy) : Result Returned := do
  let returned ← result
  ok returned.1

theorem run_erases (plan : AdmittedPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) :
    erase (run plan initial policy) = continuation.DelayPlan.execute plan.val initial.1 policy.val initial.2 := by
  rw [← Caller.observe_erases]
  unfold run
  cases Caller.observe plan.val initial policy.val <;> rfl

theorem run_returns (plan : AdmittedPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : Returned) :
    continuation.DelayPlan.execute plan.val initial.1 policy.val initial.2 = ok returned ↔
      ∃ evidence, run plan initial policy = ok ⟨returned, evidence⟩ := by
  rw [← run_erases]
  cases actual : run plan initial policy with
  | ok value =>
    rcases value with ⟨value, evidence⟩
    simp only [erase, bind_tc_ok, Result.ok.injEq]
    constructor
    · intro same; subst returned; exact ⟨evidence, rfl⟩
    · rintro ⟨_, same⟩; exact congrArg Sigma.fst same
  | fail _ => simp [erase]
  | div => simp [erase]

theorem run_failure (plan : AdmittedPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) (error : Aeneas.Std.Error) :
    run plan initial policy = .fail error ↔
      continuation.DelayPlan.execute plan.val initial.1 policy.val initial.2 = .fail error := by
  rw [← run_erases]
  cases run plan initial policy <;> simp [erase]

theorem run_divergence (plan : AdmittedPlan) (initial : Owner) (policy : Policy.AdmittedPolicy) :
    run plan initial policy = .div ↔
      continuation.DelayPlan.execute plan.val initial.1 policy.val initial.2 = .div := by
  rw [← run_erases]
  cases run plan initial policy <;> simp [erase]

end Navier.Verification.ObservedCaller

/-- info: 'Navier.Verification.ObservedCaller.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.step

/-- info: 'Navier.Verification.ObservedCaller.private_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.private_refusal

/-- info: 'Navier.Verification.ObservedCaller.interrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.interrupted

/-- info: 'Navier.Verification.ObservedCaller.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.history

/-- info: 'Navier.Verification.ObservedCaller.History.debits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.History.debits

/-- info: 'Navier.Verification.ObservedCaller.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.contact

/-- info: 'Navier.Verification.ObservedCaller.Contact.permitted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.Contact.permitted_eq

/-- info: 'Navier.Verification.ObservedCaller.Contact.selected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.Contact.selected_eq

/-- info: 'Navier.Verification.ObservedCaller.contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.contacts

/-- info: 'Navier.Verification.ObservedCaller.Witness.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.Witness.history

/-- info: 'Navier.Verification.ObservedCaller.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.run_erases

/-- info: 'Navier.Verification.ObservedCaller.run_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.run_returns

/-- info: 'Navier.Verification.ObservedCaller.run_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.run_failure

/-- info: 'Navier.Verification.ObservedCaller.run_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ObservedCaller.run_divergence
