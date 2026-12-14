import Navier.PublicExecution
import Navier.Observation
import Navier.Interval

/-! The bounded caller follows its actual first receipt and returned resource owner. -/

namespace Navier.SourceProofs.Caller

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open continuation

variable [PublicTypes] [PublicOperations]

abbrev Owner := Simulation × InventoryBudget
abbrev Value := State × InventoryAcceptance
abbrev Decision := core.result.Result Value HybridError
abbrev Returned := core.result.Result DelayContact HybridError × Owner

def Valid (plan : DelayPlan) : Prop :=
  Interval.Finite plan.first ∧ Interval.Finite plan.exact ∧ Interval.Finite plan.inexact

abbrev AdmittedPlan := { plan : DelayPlan // Valid plan }

def call (owner : Owner) (target : F64) (policy : InventoryPolicy) :=
  Simulation.advance_until_checked owner.1 target policy owner.2

def read (selected : observation.DelayObservation) (receipt : InventoryAcceptance) (owner : Owner) : Bool :=
  Observation.readout selected receipt owner.1.budget owner.2

def permitted (receipt : InventoryAcceptance) (owner : Owner) : Bool :=
  read .DelayAllowances receipt owner && read .CheckerCredit receipt owner

def selected (plan : DelayPlan) (receipt : InventoryAcceptance) (owner : Owner) : F64 :=
  if read .ExactInventory receipt owner then plan.exact else plan.inexact

omit [PublicOperations] in
theorem selected_finite (plan : AdmittedPlan) (receipt : InventoryAcceptance) (owner : Owner) :
    Interval.Finite (selected plan.val receipt owner) := by
  unfold selected
  split
  · exact plan.property.2.1
  · exact plan.property.2.2

def receiptOnly : Decision → core.result.Result InventoryAcceptance HybridError
  | .Ok value => .Ok value.2
  | .Err error => .Err error

def finish (first : InventoryAcceptance) (exact : Bool) (second : Decision × Owner) : Returned :=
  (.Ok ⟨first, some ⟨exact, receiptOnly second.1⟩⟩, second.2)

def receipts (returned : Returned) : List InventoryAcceptance :=
  match returned.1 with
  | .Err _ => []
  | .Ok contact => contact.first :: (match contact.continuation with
    | some ⟨_, .Ok receipt⟩ => [receipt]
    | _ => [])

def refusal (returned : Returned) : Option HybridError :=
  match returned.1 with
  | .Err error => some error
  | .Ok contact => match contact.continuation with
    | some ⟨_, .Err error⟩ => some error
    | _ => none

def afterFirst (plan : DelayPlan) (policy : InventoryPolicy) (first : Decision × Owner) : Result Returned :=
  match first.1 with
  | .Err error => ok (.Err error, first.2)
  | .Ok value =>
    if permitted value.2 first.2 then do
      let second ← call first.2 (selected plan value.2 first.2) policy
      ok (finish value.2 (read .ExactInventory value.2 first.2) second)
    else ok (.Ok ⟨value.2, none⟩, first.2)

theorem source_eq (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) :
    DelayPlan.execute plan initial.1 policy initial.2 = (do
      let first ← call initial plan.first policy
      afterFirst plan policy first) := by
  unfold DelayPlan.execute call
  simp only [horizon.Horizon.value, bind_tc_ok]
  congr 1
  funext first
  rcases first with ⟨decision, owner, checks⟩
  cases decision with
  | Err _ => rfl
  | Ok value =>
    rcases value with ⟨retired, receipt⟩
    simp only [Simulation.delay_budget, bind_tc_ok, Observation.read_source]
    cases allowances : Observation.readout .DelayAllowances receipt owner.budget checks <;>
      cases credit : Observation.readout .CheckerCredit receipt owner.budget checks <;>
      simp [afterFirst, permitted, read, allowances, credit]
    unfold selected call
    cases exact : Observation.readout .ExactInventory receipt owner.budget checks <;>
      simp only [read, exact, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    all_goals
      congr 1
      funext second
      rcases second with ⟨decision, owner, checks⟩
      cases decision <;> rfl

inductive Run (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) : Returned → Type
  | refused {error : HybridError} {owner : Owner}
      (first : call initial plan.first policy = ok (.Err error, owner)) :
      Run plan initial policy (.Err error, owner)
  | stopped {value : Value} {middle : Owner}
      (first : call initial plan.first policy = ok (.Ok value, middle))
      (stop : permitted value.2 middle = false) :
      Run plan initial policy (.Ok ⟨value.2, none⟩, middle)
  | continued {value : Value} {middle : Owner} {second : Decision × Owner}
      (first : call initial plan.first policy = ok (.Ok value, middle))
      (ready : permitted value.2 middle = true)
      (next : call middle (selected plan value.2 middle) policy = ok second) :
      Run plan initial policy (finish value.2 (read .ExactInventory value.2 middle) second)

theorem Run.source {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy} {returned : Returned}
    (run : Run plan initial policy returned) :
    DelayPlan.execute plan initial.1 policy initial.2 = ok returned := by
  rw [source_eq]
  cases run with
  | refused first => simp only [first, bind_tc_ok, afterFirst]
  | stopped first stop => simp only [first, bind_tc_ok, afterFirst, stop, Bool.false_eq_true, if_false]
  | continued first ready next =>
    simp only [first, bind_tc_ok, afterFirst, ready, ↓reduceIte, next]

theorem Run.owner_frame {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy} {returned : Returned}
    (run : Run plan initial policy returned) :
    returned.2.1.gate = initial.1.gate ∧ returned.2.1.model = initial.1.model ∧
      returned.2.1.initial_inventory = initial.1.initial_inventory ∧ returned.2.1.tolerance = initial.1.tolerance := by
  cases run with
  | refused first => exact PublicExecution.returned_frame _ _ _ _ _ first
  | stopped first _ => exact PublicExecution.returned_frame _ _ _ _ _ first
  | continued first _ next =>
    have one := PublicExecution.returned_frame _ _ _ _ _ first
    have two := PublicExecution.returned_frame _ _ _ _ _ next
    exact ⟨two.1.trans one.1, two.2.1.trans one.2.1,
      two.2.2.1.trans one.2.2.1, two.2.2.2.trans one.2.2.2⟩

theorem returned_run (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) (returned : Returned)
    (actual : DelayPlan.execute plan initial.1 policy initial.2 = ok returned) :
    Nonempty (Run plan initial policy returned) := by
  rw [source_eq] at actual
  cases first : call initial plan.first policy with
  | fail _ => simp only [first, bind_tc_fail] at actual; contradiction
  | div => simp only [first, bind_tc_div] at actual; contradiction
  | ok result =>
    rcases result with ⟨decision, middle⟩
    rw [first, bind_tc_ok] at actual
    cases decision with
    | Err error =>
      have same : (.Err error, middle) = returned := Result.ok.inj actual
      subst returned
      exact ⟨.refused first⟩
    | Ok value =>
      simp only [afterFirst] at actual
      cases allowed : permitted value.2 middle
      · simp only [allowed, Bool.false_eq_true, if_false] at actual
        cases Result.ok.inj actual
        exact ⟨.stopped first allowed⟩
      · simp only [allowed, ↓reduceIte] at actual
        cases second : call middle (selected plan value.2 middle) policy with
        | fail _ => simp only [second, bind_tc_fail] at actual; contradiction
        | div => simp only [second, bind_tc_div] at actual; contradiction
        | ok result =>
          rw [second, bind_tc_ok] at actual
          cases Result.ok.inj actual
          exact ⟨.continued first allowed second⟩

theorem returned_iff (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) (returned : Returned) :
    DelayPlan.execute plan initial.1 policy initial.2 = ok returned ↔ Nonempty (Run plan initial policy returned) :=
  ⟨returned_run plan initial policy returned, fun ⟨run⟩ => run.source⟩

def Run.calls {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy} {returned : Returned} :
    Run plan initial policy returned → Nat
  | .refused _ => 1
  | .stopped _ _ => 1
  | .continued _ _ _ => 2

def Run.reads {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy} {returned : Returned} :
    Run plan initial policy returned → Nat
  | .refused _ => 0
  | .stopped _ _ => 2
  | .continued _ _ _ => 3

theorem Run.bounded {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy} {returned : Returned}
    (run : Run plan initial policy returned) : run.calls ≤ 2 ∧ run.reads ≤ 3 := by
  cases run <;> simp [calls, reads]

abbrev Certified (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) :=
  Result (Sigma (Run plan initial policy))

noncomputable def observe (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) :
    Certified plan initial policy :=
  match actual : DelayPlan.execute plan initial.1 policy initial.2 with
  | .ok returned => ok ⟨returned, Classical.choice (returned_run plan initial policy returned actual)⟩
  | .fail error => .fail error
  | .div => .div

def erase {plan : DelayPlan} {initial : Owner} {policy : InventoryPolicy}
    (result : Certified plan initial policy) : Result Returned := do
  let returned ← result
  ok returned.1

theorem observe_erases (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) :
    erase (observe plan initial policy) = DelayPlan.execute plan initial.1 policy initial.2 := by
  unfold observe
  split <;> rename_i actual <;> simp only [erase, bind_tc_ok, bind_tc_fail, bind_tc_div] <;> exact actual.symm

theorem observe_failure (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) (error : Aeneas.Std.Error) :
    observe plan initial policy = .fail error ↔ DelayPlan.execute plan initial.1 policy initial.2 = .fail error := by
  unfold observe
  split <;> simp_all

theorem observe_divergence (plan : DelayPlan) (initial : Owner) (policy : InventoryPolicy) :
    observe plan initial policy = .div ↔ DelayPlan.execute plan initial.1 policy initial.2 = .div := by
  unfold observe
  split <;> simp_all

end Navier.SourceProofs.Caller

/-- info: 'Navier.SourceProofs.Caller.selected_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.selected_finite

/-- info: 'Navier.SourceProofs.Caller.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.source_eq

/-- info: 'Navier.SourceProofs.Caller.Run.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.Run.source

/-- info: 'Navier.SourceProofs.Caller.Run.owner_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.Run.owner_frame

/-- info: 'Navier.SourceProofs.Caller.returned_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.returned_run

/-- info: 'Navier.SourceProofs.Caller.returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.returned_iff

/-- info: 'Navier.SourceProofs.Caller.Run.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.Run.bounded

/-- info: 'Navier.SourceProofs.Caller.observe_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.observe_erases

/-- info: 'Navier.SourceProofs.Caller.observe_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.observe_failure

/-- info: 'Navier.SourceProofs.Caller.observe_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Caller.observe_divergence
