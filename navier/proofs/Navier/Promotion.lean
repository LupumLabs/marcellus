import Navier.Construction

/-! Promote a measured owner while retaining its actual backward function and checker debit. -/

namespace Navier.SourceProofs.Promotion

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs.Policy

abbrev CheckedResult := core.result.Result (PreparedDelay State InventoryAcceptance) InventoryError
abbrev RawReturn := CheckedResult × (CheckedResult → PreparedDelay State Acceptance) × InventoryBudget

def restore (prepared : PreparedDelay State Acceptance) (result : CheckedResult) : PreparedDelay State Acceptance :=
  match result with
  | .Ok ⟨state, remaining, _, _⟩ => { prepared with state, remaining }
  | .Err _ => prepared

theorem check_success (prepared : PreparedDelay State Acceptance) (policy : InventoryPolicy)
    (budget returned : InventoryBudget) (candidate : State) (receipt : InventoryAcceptance)
    (checked : delay.check_candidate prepared.state prepared.candidate prepared.acceptance policy budget =
      ok (.Ok (candidate, receipt), returned)) :
    delay.check_prepared prepared policy budget =
      ok (.Ok ⟨prepared.state, prepared.remaining, candidate, receipt⟩, restore prepared, returned) := by
  simp! only [delay.check_prepared, checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  congr 3
  funext result
  cases result with
  | Ok value => cases value; rfl
  | Err _ => rfl

theorem check_refusal (prepared : PreparedDelay State Acceptance) (policy : InventoryPolicy)
    (budget returned : InventoryBudget) (error : InventoryError)
    (checked : delay.check_candidate prepared.state prepared.candidate prepared.acceptance policy budget =
      ok (.Err error, returned)) :
    delay.check_prepared prepared policy budget = ok (.Err error, fun _ => prepared, returned) := by
  simp! only [delay.check_prepared, checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

def Checked (policy : InventoryPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) (returned : RawReturn) : Prop :=
  match returned.1 with
  | .Ok promoted => promoted.state = prepared.state ∧ promoted.remaining = prepared.remaining ∧
      returned.2.1 = restore prepared ∧
      Construction.Checked policy prepared.state prepared.candidate prepared.acceptance budget
        (.Ok (promoted.candidate, promoted.acceptance), returned.2.2)
  | .Err error => returned.2.1 = (fun _ => prepared) ∧
      Construction.Checked policy prepared.state prepared.candidate prepared.acceptance budget
        (.Err error, returned.2.2)

theorem check_ordinary (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) :
    ∃ returned, delay.check_prepared prepared policy.val budget = ok returned ∧
      Checked policy.val prepared budget returned := by
  obtain ⟨⟨result, returned⟩, actual, checked⟩ := Construction.check_ordinary policy
    prepared.state prepared.candidate prepared.acceptance budget
  cases result with
  | Ok pair =>
    rcases pair with ⟨candidate, receipt⟩
    exact ⟨(.Ok ⟨prepared.state, prepared.remaining, candidate, receipt⟩, restore prepared, returned),
      check_success prepared policy.val budget returned candidate receipt actual, rfl, rfl, rfl, checked⟩
  | Err error =>
    exact ⟨(.Err error, (fun _ => prepared), returned),
      check_refusal prepared policy.val budget returned error actual, rfl, checked⟩

theorem check_returns_checked (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) (returned : RawReturn)
    (actual : delay.check_prepared prepared policy.val budget = ok returned) :
    Checked policy.val prepared budget returned := by
  obtain ⟨result, equation, checked⟩ := check_ordinary policy prepared budget
  rw [actual] at equation
  cases equation
  exact checked

theorem check_exhausted (prepared : PreparedDelay State Acceptance) (policy : InventoryPolicy)
    (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    delay.check_prepared prepared policy budget = ok (.Err .Work, fun _ => prepared, budget) := by
  exact check_refusal prepared policy budget budget .Work
    (Construction.check_exhausted prepared.state prepared.candidate prepared.acceptance policy budget empty)

abbrev CertifiedOutcome (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) := { returned // Checked policy.val prepared budget returned }

noncomputable def certifiedCheck (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) : Result (CertifiedOutcome policy prepared budget) :=
  match actual : delay.check_prepared prepared policy.val budget with
  | .ok returned => ok ⟨returned, check_returns_checked policy prepared budget returned actual⟩
  | .fail error => .fail error
  | .div => .div

theorem certifiedCheck_erases (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) :
    (do
      let returned ← certifiedCheck policy prepared budget
      ok returned.val) = delay.check_prepared prepared policy.val budget := by
  unfold certifiedCheck
  split <;> simp_all

theorem certifiedCheck_ordinary (policy : AdmittedPolicy) (prepared : PreparedDelay State Acceptance)
    (budget : InventoryBudget) :
    ∃ returned, certifiedCheck policy prepared budget = ok returned := by
  obtain ⟨returned, actual, _⟩ := check_ordinary policy prepared budget
  unfold certifiedCheck
  split <;> simp_all

end Navier.SourceProofs.Promotion

/-- info: 'Navier.SourceProofs.Promotion.check_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.check_success

/-- info: 'Navier.SourceProofs.Promotion.check_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.check_refusal

/-- info: 'Navier.SourceProofs.Promotion.check_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.check_ordinary

/-- info: 'Navier.SourceProofs.Promotion.check_returns_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.check_returns_checked

/-- info: 'Navier.SourceProofs.Promotion.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.check_exhausted

/-- info: 'Navier.SourceProofs.Promotion.certifiedCheck_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.certifiedCheck_erases

/-- info: 'Navier.SourceProofs.Promotion.certifiedCheck_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Promotion.certifiedCheck_ordinary
