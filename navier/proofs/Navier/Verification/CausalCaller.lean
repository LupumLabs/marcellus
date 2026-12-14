import Navier.Verification.ReferenceContact

/-!
The driver sees complete public requests and prior service returns. Controller
readouts are private to this contract. Native provider microsteps are not exposed.
-/

namespace Navier.Verification.CausalCaller

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs

variable [PublicTypes]

structure Request where
  owner : Caller.Owner
  target : F64
  policy : InventoryPolicy

/-- This is historical return data, not a second live installation capability. -/
structure Prefix where
  request : Request
  value : Caller.Value
  owner : Caller.Owner

structure Continuation where
  prior : Prefix
  target : F64

def Continuation.request (next : Continuation) : Request :=
  ⟨next.prior.owner, next.target, next.prior.request.policy⟩

abbrev Reply := Caller.Decision × Caller.Owner
abbrev Read := InventoryAcceptance → Caller.Owner → Bool

/-- The second resolution may depend on the first complete return, never its future. -/
structure Driver where
  first : Request → Result Reply
  next : Continuation → Result Reply

def actualRead : Read := Caller.read .ExactInventory

def referenceRead : Read := fun _ _ => true

def Prefix.next (prior : Prefix) (plan : continuation.DelayPlan) (read : Read) : Continuation :=
  ⟨prior, if read prior.value.2 prior.owner then plan.exact else plan.inexact⟩

def resume (driver : Driver) (plan : continuation.DelayPlan) (read : Read)
    (request : Request) (first : Reply) : Result Caller.Returned :=
  match first.1 with
  | .Err error => ok (.Err error, first.2)
  | .Ok value =>
    if Caller.permitted value.2 first.2 then do
      let second ← driver.next ((Prefix.mk request value first.2).next plan read)
      ok (Caller.finish value.2 (read value.2 first.2) second)
    else ok (.Ok ⟨value.2, none⟩, first.2)

def run (driver : Driver) (plan : continuation.DelayPlan) (read : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy) : Result Caller.Returned := do
  let first ← driver.first ⟨initial, plan.first, policy⟩
  resume driver plan read ⟨initial, plan.first, policy⟩ first

def native [PublicOperations] : Driver where
  first request := Caller.call request.owner request.target request.policy
  next next := Caller.call next.request.owner next.request.target next.request.policy

theorem native_source [PublicOperations] (plan : continuation.DelayPlan)
    (initial : Caller.Owner) (policy : InventoryPolicy) :
    run native plan actualRead initial policy =
      continuation.DelayPlan.execute plan initial.1 policy initial.2 := by
  rw [Caller.source_eq]
  rfl

theorem first_independent (driver : Driver) (left right : continuation.DelayPlan)
    (initial : Caller.Owner) (policy : InventoryPolicy) (same : left.first = right.first) :
    driver.first ⟨initial, left.first, policy⟩ = driver.first ⟨initial, right.first, policy⟩ := by
  rw [same]

theorem next_request_owner (prior : Prefix) (plan : continuation.DelayPlan) (read : Read) :
    (prior.next plan read).request.owner = prior.owner := rfl

theorem next_request_policy (prior : Prefix) (plan : continuation.DelayPlan) (read : Read) :
    (prior.next plan read).request.policy = prior.request.policy := rfl

theorem next_eq_iff (prior : Prefix) (plan : continuation.DelayPlan) (left right : Read) :
    prior.next plan left = prior.next plan right ↔
      left prior.value.2 prior.owner = right prior.value.2 prior.owner ∨
        plan.exact = plan.inexact := by
  cases leftResult : left prior.value.2 prior.owner <;>
    cases rightResult : right prior.value.2 prior.owner <;>
    simp [Prefix.next, leftResult, rightResult, eq_comm]

theorem next_resolution (driver : Driver) (prior : Prefix) (plan : continuation.DelayPlan)
    (left right : Read)
    (same : prior.next plan left = prior.next plan right) :
    driver.next (prior.next plan left) = driver.next (prior.next plan right) := by
  rw [same]

theorem routed_next_iff (prior : Prefix) (choose : Bool → Bool) (plan : continuation.DelayPlan) :
    prior.next (Selection.Routing.plan choose plan) actualRead =
      prior.next (Selection.Routing.plan choose plan) referenceRead ↔
      actualRead prior.value.2 prior.owner = true ∨ choose false = choose true ∨ plan.exact = plan.inexact := by
  cases observed : actualRead prior.value.2 prior.owner <;>
    cases no : choose false <;> cases yes : choose true <;>
    simp [next_eq_iff, referenceRead, observed, Selection.Routing.plan, no, yes, eq_comm]

theorem checked_read_iff {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (contact : ObservedCaller.Contact initial policy value owner) :
    actualRead value.2 owner = true ↔ ReferenceDecision.inventory initial = ReferenceDecision.inventory owner :=
  PublicObservation.exact_inventory contact.witness (PublicObservation.bind .ExactInventory contact.witness)

theorem checked_next_iff {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (contact : ObservedCaller.Contact initial policy value owner)
    (choose : Bool → Bool) (plan : continuation.DelayPlan) :
    (Prefix.mk ⟨initial, plan.first, policy.val⟩ value owner).next (Selection.Routing.plan choose plan) actualRead =
      (Prefix.mk ⟨initial, plan.first, policy.val⟩ value owner).next
        (Selection.Routing.plan choose plan) referenceRead ↔
      ReferenceDecision.inventory initial = ReferenceDecision.inventory owner ∨
        choose false = choose true ∨ plan.exact = plan.inexact := by
  rw [routed_next_iff, checked_read_iff contact]

theorem bound_next_iff [PublicOperations] {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {contact : ObservedCaller.Contact initial policy value owner}
    (choose : Bool → Bool) (plan : continuation.DelayPlan) {ring : Endpoint.Ring}
    (bound : ReferenceContact.Bound contact plan.first ring) :
    (Prefix.mk ⟨initial, plan.first, policy.val⟩ value owner).next (Selection.Routing.plan choose plan) actualRead =
      (Prefix.mk ⟨initial, plan.first, policy.val⟩ value owner).next
        (Selection.Routing.plan choose plan) referenceRead ↔
      (∑ i, bound.request.candidate.real i) = bound.reference.inventory bound.reference.destination ∨
        choose false = choose true ∨ plan.exact = plan.inexact := by
  rw [checked_next_iff contact, bound.endpoint_inventory_iff]

/-- The observation keeps tags, receipts and the complete owner, omitting the branch readout. -/
abbrev View := core.result.Result
  (InventoryAcceptance × Option (core.result.Result InventoryAcceptance HybridError)) HybridError × Caller.Owner

def view (returned : Caller.Returned) : View :=
  (match returned.1 with
    | .Err error => .Err error
    | .Ok contact => .Ok (contact.first, contact.continuation.map fun next => next.2), returned.2)

def project (result : Result Caller.Returned) : Result View := do
  let returned ← result
  ok (view returned)

theorem finish_view (receipt : InventoryAcceptance) (left right : Bool) (second : Reply) :
    view (Caller.finish receipt left second) = view (Caller.finish receipt right second) := rfl

theorem view_can_hide_disagreement (receipt : InventoryAcceptance) (second : Reply) :
    view (Caller.finish receipt false second) = view (Caller.finish receipt true second) ∧
      Caller.finish receipt false second ≠ Caller.finish receipt true second := by
  simp [Caller.finish, view]

theorem resume_project (driver : Driver) (plan : continuation.DelayPlan) (left right : Read)
    (request : Request) (first : Reply)
    (compatible : ∀ value owner, first = (.Ok value, owner) →
      Caller.permitted value.2 owner = true →
      (Prefix.mk request value owner).next plan left = (Prefix.mk request value owner).next plan right) :
    project (resume driver plan left request first) = project (resume driver plan right request first) := by
  rcases first with ⟨decision, owner⟩
  cases decision with
  | Err error => rfl
  | Ok value =>
    by_cases ready : Caller.permitted value.2 owner = true
    · have same := compatible value owner rfl ready
      simp only [resume, ready, ↓reduceIte]
      rw [same]
      cases driver.next ((Prefix.mk request value owner).next plan right) <;> rfl
    · simp [resume, ready]

theorem run_project (driver : Driver) (plan : continuation.DelayPlan) (left right : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy)
    (compatible : ∀ value owner, driver.first ⟨initial, plan.first, policy⟩ = ok (.Ok value, owner) →
      Caller.permitted value.2 owner = true →
      (Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan left =
        (Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan right) :
    project (run driver plan left initial policy) = project (run driver plan right initial policy) := by
  unfold run
  cases first : driver.first ⟨initial, plan.first, policy⟩ with
  | fail error => rfl
  | div => rfl
  | ok returned =>
    simp only [bind_tc_ok]
    apply resume_project
    intro value owner same ready
    subst returned
    exact compatible value owner first ready

theorem run_eq (driver : Driver) (plan : continuation.DelayPlan) (left right : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy)
    (compatible : ∀ value owner, driver.first ⟨initial, plan.first, policy⟩ = ok (.Ok value, owner) →
      Caller.permitted value.2 owner = true → left value.2 owner = right value.2 owner) :
    run driver plan left initial policy = run driver plan right initial policy := by
  unfold run
  cases first : driver.first ⟨initial, plan.first, policy⟩ with
  | fail error => rfl
  | div => rfl
  | ok returned =>
    rcases returned with ⟨decision, owner⟩
    cases decision with
    | Err error => rfl
    | Ok value =>
      by_cases ready : Caller.permitted value.2 owner = true
      · have same := compatible value owner first ready
        simp only [bind_tc_ok, resume, ready, ↓reduceIte, Prefix.next, same]
      · simp [resume, ready]

theorem duplicate_targets_project (driver : Driver) (plan : continuation.DelayPlan) (left right : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy) (same : plan.exact = plan.inexact) :
    project (run driver plan left initial policy) = project (run driver plan right initial policy) := by
  apply run_project
  intro value owner _ _
  exact (next_eq_iff _ _ _ _).mpr (Or.inr same)

theorem native_project_reference [PublicOperations] (choose : Bool → Bool) (plan : continuation.DelayPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy)
    (compatible : ∀ value owner, Caller.call initial plan.first policy.val = ok (.Ok value, owner) →
      Caller.permitted value.2 owner = true →
      ReferenceDecision.inventory initial = ReferenceDecision.inventory owner ∨
        choose false = choose true ∨ plan.exact = plan.inexact) :
    project (continuation.DelayPlan.execute (Selection.Routing.plan choose plan) initial.1 policy.val initial.2) =
      project (run native (Selection.Routing.plan choose plan) referenceRead initial policy.val) := by
  rw [← native_source]
  apply run_project
  intro value owner actual ready
  let contact := ObservedCaller.contact initial owner plan.first policy value actual
  exact (checked_next_iff contact choose plan).mpr (compatible value owner actual ready)

theorem failure_iff (driver : Driver) (plan : continuation.DelayPlan) (read : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy) (error : Aeneas.Std.Error) :
    run driver plan read initial policy = .fail error ↔
      driver.first ⟨initial, plan.first, policy⟩ = .fail error ∨
      ∃ value owner, driver.first ⟨initial, plan.first, policy⟩ = ok (.Ok value, owner) ∧
        Caller.permitted value.2 owner = true ∧
        driver.next ((Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan read) = .fail error := by
  cases first : driver.first ⟨initial, plan.first, policy⟩ with
  | fail cause => simp [run, first]
  | div => simp [run, first]
  | ok returned =>
    rcases returned with ⟨decision, owner⟩
    cases decision with
    | Err cause => simp [run, first, resume]
    | Ok value =>
      by_cases ready : Caller.permitted value.2 owner = true
      · cases second : driver.next ((Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan read) <;>
          simp [run, first, resume, ready, second]
      · simp [run, first, resume, ready]

theorem divergence_iff (driver : Driver) (plan : continuation.DelayPlan) (read : Read)
    (initial : Caller.Owner) (policy : InventoryPolicy) :
    run driver plan read initial policy = .div ↔
      driver.first ⟨initial, plan.first, policy⟩ = .div ∨
      ∃ value owner, driver.first ⟨initial, plan.first, policy⟩ = ok (.Ok value, owner) ∧
        Caller.permitted value.2 owner = true ∧
        driver.next ((Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan read) = .div := by
  cases first : driver.first ⟨initial, plan.first, policy⟩ with
  | fail cause => simp [run, first]
  | div => simp [run, first]
  | ok returned =>
    rcases returned with ⟨decision, owner⟩
    cases decision with
    | Err cause => simp [run, first, resume]
    | Ok value =>
      by_cases ready : Caller.permitted value.2 owner = true
      · cases second : driver.next ((Prefix.mk ⟨initial, plan.first, policy⟩ value owner).next plan read) <;>
          simp [run, first, resume, ready, second]
      · simp [run, first, resume, ready]

theorem native_failure_after_first [PublicOperations] (plan : continuation.DelayPlan)
    (initial middle : Caller.Owner) (policy : Policy.AdmittedPolicy) (value : Caller.Value)
    (error : Aeneas.Std.Error)
    (first : Caller.call initial plan.first policy.val = ok (.Ok value, middle))
    (ready : Caller.permitted value.2 middle = true)
    (second : Caller.call middle (Caller.selected plan value.2 middle) policy.val = .fail error) :
    continuation.DelayPlan.execute plan initial.1 policy.val initial.2 = .fail error ∧
      Nonempty (ObservedCaller.Contact initial policy value middle) := by
  refine ⟨?_, ⟨ObservedCaller.contact initial middle plan.first policy value first⟩⟩
  rw [← native_source]
  exact (failure_iff native plan actualRead initial policy.val error).mpr
    (Or.inr ⟨value, middle, first, ready, second⟩)

theorem native_divergence_after_first [PublicOperations] (plan : continuation.DelayPlan)
    (initial middle : Caller.Owner) (policy : Policy.AdmittedPolicy) (value : Caller.Value)
    (first : Caller.call initial plan.first policy.val = ok (.Ok value, middle))
    (ready : Caller.permitted value.2 middle = true)
    (second : Caller.call middle (Caller.selected plan value.2 middle) policy.val = .div) :
    continuation.DelayPlan.execute plan initial.1 policy.val initial.2 = .div ∧
      Nonempty (ObservedCaller.Contact initial policy value middle) := by
  refine ⟨?_, ⟨ObservedCaller.contact initial middle plan.first policy value first⟩⟩
  rw [← native_source]
  exact (divergence_iff native plan actualRead initial policy.val).mpr
    (Or.inr ⟨value, middle, first, ready, second⟩)

end Navier.Verification.CausalCaller

/-- info: 'Navier.Verification.CausalCaller.native_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.native_source

/-- info: 'Navier.Verification.CausalCaller.first_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.first_independent

/-- info: 'Navier.Verification.CausalCaller.next_request_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.next_request_owner

/-- info: 'Navier.Verification.CausalCaller.next_request_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.next_request_policy

/-- info: 'Navier.Verification.CausalCaller.next_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.next_eq_iff

/-- info: 'Navier.Verification.CausalCaller.next_resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.next_resolution

/-- info: 'Navier.Verification.CausalCaller.routed_next_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.routed_next_iff

/-- info: 'Navier.Verification.CausalCaller.checked_read_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.checked_read_iff

/-- info: 'Navier.Verification.CausalCaller.checked_next_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.checked_next_iff

/-- info: 'Navier.Verification.CausalCaller.bound_next_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.bound_next_iff

/-- info: 'Navier.Verification.CausalCaller.finish_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.finish_view

/-- info: 'Navier.Verification.CausalCaller.view_can_hide_disagreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.view_can_hide_disagreement

/-- info: 'Navier.Verification.CausalCaller.resume_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.resume_project

/-- info: 'Navier.Verification.CausalCaller.run_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.run_project

/-- info: 'Navier.Verification.CausalCaller.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.run_eq

/-- info: 'Navier.Verification.CausalCaller.duplicate_targets_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.duplicate_targets_project

/-- info: 'Navier.Verification.CausalCaller.native_project_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.native_project_reference

/-- info: 'Navier.Verification.CausalCaller.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.failure_iff

/-- info: 'Navier.Verification.CausalCaller.divergence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.divergence_iff

/-- info: 'Navier.Verification.CausalCaller.native_failure_after_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.native_failure_after_first

/-- info: 'Navier.Verification.CausalCaller.native_divergence_after_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CausalCaller.native_divergence_after_first
