import Navier.Verification.SelectedCaller
import Navier.Selection.Tables
import Mathlib.Data.Real.Basic

/-! Conservative-reference decisions at the actual receipt-bound selector cut.

The reference inventory predicate is true for an independently established
conservative transition. These laws compare the resulting target; they do not
construct a reference trajectory or transfer numerical installation authority.
-/

namespace Navier.Verification.ReferenceDecision

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Navier.SourceProofs.Selection

/-- The inventory observation is fixed at two declared reference cuts. -/
structure ConservativeReference (Cut : Type) where
  inventory : Cut → ℝ
  source : Cut
  destination : Cut
  conserved : inventory source = inventory destination

inductive Comparison (choose : Bool → Bool) (actual : Bool) : Type
  | observation (agrees : actual = true)
  | selection (differs : actual = false) (agrees : choose false = choose true)
  | different (differs : actual = false) (separates : choose false ≠ choose true)

def compare (choose : Bool → Bool) (actual : Bool) : Comparison choose actual :=
  if same : actual = true then .observation same
  else if selected : choose false = choose true then
    .selection (by cases actual <;> simp_all) selected
  else .different (by cases actual <;> simp_all) selected

def Comparison.observationsAgree {choose : Bool → Bool} {actual : Bool} :
    Comparison choose actual → Bool
  | .observation _ => true
  | .selection _ _ | .different _ _ => false

def Comparison.selectionsAgree {choose : Bool → Bool} {actual : Bool} :
    Comparison choose actual → Bool
  | .observation _ | .selection _ _ => true
  | .different _ _ => false

theorem Comparison.observation_iff {choose : Bool → Bool} {actual : Bool}
    (comparison : Comparison choose actual) :
    comparison.observationsAgree = true ↔ actual = true := by
  cases comparison <;> simp_all [Comparison.observationsAgree]

theorem Comparison.selection_iff {choose : Bool → Bool} {actual : Bool}
    (comparison : Comparison choose actual) :
    comparison.selectionsAgree = true ↔ choose actual = choose true := by
  cases comparison <;> simp_all [Comparison.selectionsAgree]

theorem selection_eq_iff (choose : Bool → Bool) (actual : Bool) :
    choose actual = choose true ↔ actual = true ∨ choose false = choose true := by
  cases actual <;> simp

def target (choose : Bool → Bool) (plan : continuation.DelayPlan) (actual : Bool) : F64 :=
  if choose actual then plan.exact else plan.inexact

theorem target_eq_iff (choose : Bool → Bool) (plan : continuation.DelayPlan) (actual : Bool) :
    target choose plan actual = target choose plan true ↔
      actual = true ∨ choose false = choose true ∨ plan.exact = plan.inexact := by
  cases actual <;> cases no : choose false <;> cases yes : choose true <;>
    simp [target, no, yes, eq_comm]

theorem target_ne_iff (choose : Bool → Bool) (plan : continuation.DelayPlan) (actual : Bool) :
    target choose plan actual ≠ target choose plan true ↔
      actual = false ∧ choose false ≠ choose true ∧ plan.exact ≠ plan.inexact := by
  simp only [ne_eq, target_eq_iff]
  cases actual <;> simp

theorem table_selection (no yes actual : Bool) :
    (compare (Tables.choose no yes) actual).selectionsAgree = true ↔
      actual = true ∨ no = yes := by
  rw [Comparison.selection_iff, selection_eq_iff]
  simp [Tables.choose]

variable [PublicTypes]

def inventory (owner : Caller.Owner) : Nat :=
  ((Adapter.words (Construction.buffer owner.1.state)).val.map Word.magnitude).sum

def inventoryComparison {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (source : Checked) (contact : ObservedCaller.Contact initial policy value middle)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    Comparison source.output reading.val :=
  compare source.output reading.val

theorem inventory_observation {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (source : Checked) (contact : ObservedCaller.Contact initial policy value middle)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    (inventoryComparison source contact reading).observationsAgree = true ↔
      inventory initial = inventory middle := by
  rw [Comparison.observation_iff]
  exact PublicObservation.exact_inventory contact.witness reading

theorem reference_observation {Cut : Type} (reference : ConservativeReference Cut)
    {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (source : Checked) (contact : ObservedCaller.Contact initial policy value middle)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    (inventoryComparison source contact reading).observationsAgree = true ↔
      ((reading.val = true) ↔ reference.inventory reference.source = reference.inventory reference.destination) := by
  rw [Comparison.observation_iff]
  simp only [reference.conserved, iff_true]

theorem inventory_selection {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (source : Checked) (contact : ObservedCaller.Contact initial policy value middle)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    (inventoryComparison source contact reading).selectionsAgree = true ↔
      inventory initial = inventory middle ∨ source.output false = source.output true := by
  rw [Comparison.selection_iff, selection_eq_iff]
  rw [PublicObservation.exact_inventory contact.witness reading]
  rfl

theorem inventory_target {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} (source : Checked) (original : continuation.DelayPlan)
    (contact : ObservedCaller.Contact initial policy value middle)
    (reading : PublicObservation.Reading .ExactInventory contact.witness) :
    target source.output original reading.val = target source.output original true ↔
      inventory initial = inventory middle ∨ source.output false = source.output true ∨
        original.exact = original.inexact := by
  rw [target_eq_iff, PublicObservation.exact_inventory contact.witness reading]
  rfl

variable [PublicOperations]

theorem followed_target {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {second : Caller.Decision × Caller.Owner}
    (source : Checked) (original : continuation.DelayPlan)
    (followed : ObservedCaller.Followed (Routing.plan source.output original) initial policy value middle second)
    (agrees : inventory initial = inventory middle ∨ source.output false = source.output true ∨
      original.exact = original.inexact) :
    Caller.call middle (target source.output original true) policy.val = ok second := by
  have same := (inventory_target source original followed.contact followed.exact).mpr agrees
  have actual : Caller.call middle (target source.output original followed.exact.val) policy.val = ok second := by
    cases observed : followed.exact.val <;>
      simpa [Routing.plan, target, observed] using followed.next
  rwa [same] at actual

theorem followed_separates {initial middle : Caller.Owner} {policy : Policy.AdmittedPolicy}
    {value : Caller.Value} {second : Caller.Decision × Caller.Owner}
    (source : Checked) (original : continuation.DelayPlan)
    (followed : ObservedCaller.Followed (Routing.plan source.output original) initial policy value middle second)
    (drift : inventory initial ≠ inventory middle)
    (sensitive : source.output false ≠ source.output true)
    (distinct : original.exact ≠ original.inexact) :
    target source.output original followed.exact.val ≠ target source.output original true := by
  rw [target_ne_iff]
  refine ⟨?_, sensitive, distinct⟩
  have observed := PublicObservation.exact_inventory followed.contact.witness followed.exact
  cases actual : followed.exact.val
  · rfl
  · exact False.elim (drift (observed.mp actual))

def AtReturn {Cut : Type} (reference : ConservativeReference Cut)
    (choose : Bool → Bool) {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned}
    (witness : ObservedCaller.Witness plan initial policy returned) : Type :=
  match witness.source, witness.contacts with
  | .refused _, _ => Unit
  | .stopped _ _, _ => Unit
  | .continued _ _ _, followed =>
    { comparison : Comparison choose followed.exact.val //
      comparison.observationsAgree = true ↔
        ((followed.exact.val = true) ↔
          reference.inventory reference.source = reference.inventory reference.destination) }

def annotate {Cut : Type} (reference : ConservativeReference Cut)
    (choose : Bool → Bool) {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned}
    (witness : ObservedCaller.Witness plan initial policy returned) : AtReturn reference choose witness := by
  rcases witness with ⟨run, contacts⟩
  cases run with
  | refused _ => exact ()
  | stopped _ _ => exact ()
  | continued _ _ _ =>
    refine ⟨compare choose contacts.exact.val, ?_⟩
    rw [Comparison.observation_iff]
    simp only [reference.conserved, iff_true]

abbrev Annotated {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) :=
  Result (Σ returned, Σ witness : ObservedCaller.Witness
    (Routing.plan source.output original.val) initial policy returned, AtReturn reference source.output witness)

def decorate {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy)
    (result : ObservedCaller.Certified (Routing.plan source.output original.val) initial policy) :
    Annotated reference source original initial policy := do
  let returned ← result
  ok ⟨returned.1, returned.2, annotate reference source.output returned.2⟩

def forget {Cut : Type} {reference : ConservativeReference Cut}
    {source : Checked} {original : Caller.AdmittedPlan}
    {initial : Caller.Owner} {policy : Policy.AdmittedPolicy}
    (result : Annotated reference source original initial policy) :
    ObservedCaller.Certified (Routing.plan source.output original.val) initial policy := do
  let returned ← result
  ok ⟨returned.1, returned.2.1⟩

theorem forget_decorate {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy)
    (result : ObservedCaller.Certified (Routing.plan source.output original.val) initial policy) :
    forget (decorate reference source original initial policy result) = result := by
  cases result <;> rfl

noncomputable def run {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) : Annotated reference source original initial policy :=
  decorate reference source original initial policy (ObservedCaller.run (Routing.admitted source.output original) initial policy)

def erase {Cut : Type} {reference : ConservativeReference Cut}
    {source : Checked} {original : Caller.AdmittedPlan}
    {initial : Caller.Owner} {policy : Policy.AdmittedPolicy}
    (result : Annotated reference source original initial policy) :
    Result (core.result.Result selection.Contact HybridError × Caller.Owner) := do
  let returned ← result
  ok (Routing.embed source.output returned.1)

theorem run_erases {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) :
    erase (run reference source original initial policy) =
      selection.Selector.execute source.native original.val initial.1 policy.val initial.2 := by
  rw [source.execution]
  have erased : ObservedCaller.erase (ObservedCaller.run (Routing.admitted source.output original) initial policy) =
      continuation.DelayPlan.execute (Routing.plan source.output original.val) initial.1 policy.val initial.2 :=
    ObservedCaller.run_erases (Routing.admitted source.output original) initial policy
  rw [← erased]
  unfold run decorate erase ObservedCaller.erase
  cases ObservedCaller.run (Routing.admitted source.output original) initial policy <;> rfl

theorem run_returns {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) (returned : Caller.Returned) :
    selection.Selector.execute source.native original.val initial.1 policy.val initial.2 =
        ok (Routing.embed source.output returned) ↔
      ∃ witness, run reference source original initial policy =
        ok ⟨returned, witness, annotate reference source.output witness⟩ := by
  constructor
  · intro actual
    obtain ⟨witness, observed⟩ := (SelectedCaller.checked_return source original initial policy returned).mp actual
    refine ⟨witness, ?_⟩
    unfold run decorate
    rw [observed]
    rfl
  · rintro ⟨witness, audited⟩
    have erased := congrArg erase audited
    rw [run_erases] at erased
    exact erased

theorem run_failure {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) (error : Aeneas.Std.Error) :
    run reference source original initial policy = .fail error ↔
      selection.Selector.execute source.native original.val initial.1 policy.val initial.2 = .fail error := by
  rw [← run_erases]
  cases run reference source original initial policy <;> simp [erase]

theorem run_divergence {Cut : Type} (reference : ConservativeReference Cut)
    (source : Checked) (original : Caller.AdmittedPlan)
    (initial : Caller.Owner) (policy : Policy.AdmittedPolicy) :
    run reference source original initial policy = .div ↔
      selection.Selector.execute source.native original.val initial.1 policy.val initial.2 = .div := by
  rw [← run_erases]
  cases run reference source original initial policy <;> simp [erase]

omit [PublicTypes] [PublicOperations] in
theorem identity_and_inversion_separate :
    (compare (Tables.choose false true) false).observationsAgree = false ∧
    (compare (Tables.choose false true) false).selectionsAgree = false ∧
    (compare (Tables.choose true false) false).observationsAgree = false ∧
    (compare (Tables.choose true false) false).selectionsAgree = false := by
  decide

omit [PublicTypes] [PublicOperations] in
theorem constants_preserve_disagreement (value : Bool) :
    (compare (Tables.choose value value) false).observationsAgree = false ∧
    (compare (Tables.choose value value) false).selectionsAgree = true := by
  cases value <;> decide

omit [PublicTypes] [PublicOperations] in
theorem duplicate_targets (first next : F64) :
    target (Tables.choose true false) ⟨first, next, next⟩ false =
      target (Tables.choose true false) ⟨first, next, next⟩ true ∧
    Tables.choose true false false ≠ Tables.choose true false true := by
  simp [target, Tables.choose]

end Navier.Verification.ReferenceDecision

/-- info: 'Navier.Verification.ReferenceDecision.Comparison.observation_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.Comparison.observation_iff

/-- info: 'Navier.Verification.ReferenceDecision.Comparison.selection_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.Comparison.selection_iff

/-- info: 'Navier.Verification.ReferenceDecision.selection_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.selection_eq_iff

/-- info: 'Navier.Verification.ReferenceDecision.target_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.target_eq_iff

/-- info: 'Navier.Verification.ReferenceDecision.target_ne_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.target_ne_iff

/-- info: 'Navier.Verification.ReferenceDecision.table_selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.table_selection

/-- info: 'Navier.Verification.ReferenceDecision.inventory_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.inventory_observation

/-- info: 'Navier.Verification.ReferenceDecision.reference_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.reference_observation

/-- info: 'Navier.Verification.ReferenceDecision.inventory_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.inventory_selection

/-- info: 'Navier.Verification.ReferenceDecision.inventory_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.inventory_target

/-- info: 'Navier.Verification.ReferenceDecision.followed_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.followed_target

/-- info: 'Navier.Verification.ReferenceDecision.followed_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.followed_separates

/-- info: 'Navier.Verification.ReferenceDecision.forget_decorate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.forget_decorate

/-- info: 'Navier.Verification.ReferenceDecision.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.run_erases

/-- info: 'Navier.Verification.ReferenceDecision.run_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.run_returns

/-- info: 'Navier.Verification.ReferenceDecision.run_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.run_failure

/-- info: 'Navier.Verification.ReferenceDecision.run_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.run_divergence

/-- info: 'Navier.Verification.ReferenceDecision.identity_and_inversion_separate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.identity_and_inversion_separate

/-- info: 'Navier.Verification.ReferenceDecision.constants_preserve_disagreement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.constants_preserve_disagreement

/-- info: 'Navier.Verification.ReferenceDecision.duplicate_targets' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Verification.ReferenceDecision.duplicate_targets
