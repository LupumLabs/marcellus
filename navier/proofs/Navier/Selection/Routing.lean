import Navier.Caller

/-! Checked selector output reindexes finite literals while retaining the historical read. -/

namespace Navier.SourceProofs.Selection.Routing

open Aeneas Aeneas.Std Result
open Navier.SourceProofs
open NavierSource.hybrid NavierSource.inventory
open NavierSource.hybrid.selection

variable [NavierSource.PublicTypes] [NavierSource.PublicOperations]

def plan (choose : Bool → Bool) (original : continuation.DelayPlan) : continuation.DelayPlan :=
  ⟨original.first, if choose true then original.exact else original.inexact,
    if choose false then original.exact else original.inexact⟩

omit [NavierSource.PublicTypes] [NavierSource.PublicOperations] in
theorem valid (choose : Bool → Bool) (original : Caller.AdmittedPlan) :
    Caller.Valid (plan choose original.val) := by
  refine ⟨original.property.1, ?_, ?_⟩
  all_goals
    simp only [plan]
    split
    · exact original.property.2.1
    · exact original.property.2.2

def admitted (choose : Bool → Bool) (original : Caller.AdmittedPlan) : Caller.AdmittedPlan :=
  ⟨plan choose original.val, valid choose original⟩

def embedContact (choose : Bool → Bool) (contact : continuation.DelayContact) : Contact :=
  ⟨contact.first, match contact.continuation with
    | none => .Stopped
    | some next => .Called next.exact_inventory (choose next.exact_inventory) next.result⟩

def embed (choose : Bool → Bool) (returned : Caller.Returned) :
    core.result.Result Contact HybridError × Caller.Owner :=
  (match returned.1 with
    | .Ok contact => .Ok (embedContact choose contact)
    | .Err error => .Err error, returned.2)

theorem execution (selector : Selector) (choose : Bool → Bool)
    (selection : ∀ receipt readout, Selector.select selector receipt readout = ok (.Ok (choose readout)))
    (original : continuation.DelayPlan) (initial : Caller.Owner) (policy : InventoryPolicy) :
    Selector.execute selector original initial.1 policy initial.2 = (do
      let returned ← continuation.DelayPlan.execute (plan choose original) initial.1 policy initial.2
      ok (embed choose returned)) := by
  unfold Selector.execute continuation.DelayPlan.execute
  simp only [plan, horizon.Horizon.value, bind_tc_ok]
  cases first : Simulation.advance_until_checked initial.1 original.first policy initial.2 with
  | fail error => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]
  | ok returned =>
    rcases returned with ⟨decision, owner, checks⟩
    cases decision with
    | Err error => simp only [bind_tc_ok]; rfl
    | Ok value =>
      rcases value with ⟨retired, receipt⟩
      simp only [bind_tc_ok, Simulation.delay_budget,
        Observation.read_source, selection]
      cases allowances : Observation.readout .DelayAllowances receipt owner.budget checks <;>
        cases credit : Observation.readout .CheckerCredit receipt owner.budget checks <;>
        simp_all [embed, embedContact]
      cases exact : Observation.readout .ExactInventory receipt owner.budget checks <;>
        simp_all
      all_goals
        cases choiceFalse : choose false <;> cases choiceTrue : choose true <;> simp_all
      all_goals
        intro decision owner checks _
        cases decision with
        | Err error => simp_all
        | Ok value =>
          rcases value with ⟨state, accepted⟩
          simp_all

def erase (returned : core.result.Result Contact HybridError × Caller.Owner) : Option Caller.Returned :=
  match returned.1 with
  | .Err error => some (.Err error, returned.2)
  | .Ok contact => match contact.continuation with
    | .Stopped => some (.Ok ⟨contact.first, none⟩, returned.2)
    | .SelectionRefused _ => none
    | .Called readout _ result => some (.Ok ⟨contact.first, some ⟨readout, result⟩⟩, returned.2)

omit [NavierSource.PublicOperations] in
theorem erase_embed (choose : Bool → Bool) (returned : Caller.Returned) :
    erase (embed choose returned) = some returned := by
  rcases returned with ⟨decision, owner⟩
  cases decision with
  | Err error => rfl
  | Ok contact =>
    rcases contact with ⟨receipt, next⟩
    cases next <;> rfl

omit [NavierSource.PublicOperations] in
theorem embed_injective (choose : Bool → Bool) : Function.Injective (embed choose) := by
  intro left right equal
  have same := congrArg erase equal
  rw [erase_embed, erase_embed] at same
  exact Option.some.inj same

theorem returned_iff (selector : Selector) (choose : Bool → Bool)
    (selection : ∀ receipt readout, Selector.select selector receipt readout = ok (.Ok (choose readout)))
    (original : continuation.DelayPlan) (initial : Caller.Owner) (policy : InventoryPolicy)
    (returned : Caller.Returned) :
    Selector.execute selector original initial.1 policy initial.2 = ok (embed choose returned) ↔
      continuation.DelayPlan.execute (plan choose original) initial.1 policy initial.2 = ok returned := by
  rw [execution selector choose selection]
  cases actual : continuation.DelayPlan.execute (plan choose original) initial.1 policy initial.2 with
  | fail error => simp
  | div => simp
  | ok result =>
    simp only [bind_tc_ok]
    constructor
    · intro equal
      exact congrArg Result.ok (embed_injective choose (Result.ok.inj equal))
    · intro equal
      exact congrArg (fun value => ok (embed choose value)) (Result.ok.inj equal)

theorem ordinary_return (selector : Selector) (choose : Bool → Bool)
    (selection : ∀ receipt readout, Selector.select selector receipt readout = ok (.Ok (choose readout)))
    (original : continuation.DelayPlan) (initial : Caller.Owner) (policy : InventoryPolicy)
    (actualReturned : core.result.Result Contact HybridError × Caller.Owner)
    (actual : Selector.execute selector original initial.1 policy initial.2 = ok actualReturned) :
    ∃ returned, actualReturned = embed choose returned ∧
      continuation.DelayPlan.execute (plan choose original) initial.1 policy initial.2 = ok returned := by
  rw [execution selector choose selection] at actual
  cases branch : continuation.DelayPlan.execute (plan choose original) initial.1 policy initial.2 with
  | fail error => simp_all
  | div => simp_all
  | ok returned =>
    refine ⟨returned, ?_, rfl⟩
    have same : ok (embed choose returned) = ok actualReturned := by
      simpa only [branch, bind_tc_ok] using actual
    exact (Result.ok.inj same).symm

theorem bounded_return (selector : Selector) (choose : Bool → Bool)
    (selection : ∀ receipt readout, Selector.select selector receipt readout = ok (.Ok (choose readout)))
    (original : continuation.DelayPlan) (initial : Caller.Owner) (policy : InventoryPolicy)
    (actualReturned : core.result.Result Contact HybridError × Caller.Owner)
    (actual : Selector.execute selector original initial.1 policy initial.2 = ok actualReturned) :
    ∃ returned, actualReturned = embed choose returned ∧
      ∃ run : Caller.Run (plan choose original) initial policy returned,
        run.calls ≤ 2 ∧ run.reads ≤ 3 := by
  obtain ⟨returned, same, executed⟩ := ordinary_return selector choose selection original initial policy actualReturned actual
  obtain ⟨run⟩ := Caller.returned_run (plan choose original) initial policy returned executed
  exact ⟨returned, same, run, run.bounded⟩

end Navier.SourceProofs.Selection.Routing

/-- info: 'Navier.SourceProofs.Selection.Routing.valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.valid
/-- info: 'Navier.SourceProofs.Selection.Routing.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.execution
/-- info: 'Navier.SourceProofs.Selection.Routing.erase_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.erase_embed
/-- info: 'Navier.SourceProofs.Selection.Routing.embed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.embed_injective
/-- info: 'Navier.SourceProofs.Selection.Routing.returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.returned_iff
/-- info: 'Navier.SourceProofs.Selection.Routing.ordinary_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.ordinary_return
/-- info: 'Navier.SourceProofs.Selection.Routing.bounded_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Selection.Routing.bounded_return
