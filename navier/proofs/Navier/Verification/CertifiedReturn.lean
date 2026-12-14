import ResultModel.Dependent
import Navier.Verification.OperationalReturn

/-!
Attach evidence to actual returns through the prototype's existing result
calculus. Refusals retain their complete returned state. Erasure preserves
ordinary outcomes, outer failure and divergence without a totality premise.
-/

namespace Navier.Verification.CertifiedReturn

open Aeneas Aeneas.Std
open Navier.Semantics.OperationalOutcome
open Navier.Verification.OperationalReturn
open NavierSource.hybrid

namespace Joint

variable {Index : Type} {State Value Failure : Index → Type}

abbrev Computation := MinervaExtract.ResultModel.Dependent.Computation
  (Return State Value) (Return State Failure)

def encode (call : Result (Outcome State Value Failure)) :
    Computation (State := State) (Value := Value) (Failure := Failure) :=
  match call with
  | .ok (.returned returned) => .ok (.Ok returned)
  | .ok (.refused refusal) => .ok (.Err refusal)
  | .fail error => .fail error
  | .div => .div

def decode (call : Computation (State := State) (Value := Value) (Failure := Failure)) :
    Result (Outcome State Value Failure) :=
  match call with
  | .ok (.Ok returned) => .ok (.returned returned)
  | .ok (.Err refusal) => .ok (.refused refusal)
  | .fail error => .fail error
  | .div => .div

theorem decode_encode (call : Result (Outcome State Value Failure)) :
    decode (encode call) = call := by
  cases call with
  | ok outcome => cases outcome <;> rfl
  | fail _ => rfl
  | div => rfl

theorem encode_decode
    (call : Computation (State := State) (Value := Value) (Failure := Failure)) :
    encode (decode call) = call := by
  cases call with
  | ok outcome => cases outcome <;> rfl
  | fail _ => rfl
  | div => rfl

theorem encode_return_iff (call : Result (Outcome State Value Failure))
    (returned : Return State Value) :
    encode call = .ok (.Ok returned) ↔ call = .ok (.returned returned) := by
  constructor
  · intro equality
    have actual := congrArg decode equality
    rw [decode_encode] at actual
    exact actual
  · intro equality
    rw [equality]
    rfl

variable (call : Result (Outcome State Value Failure)) (Evidence : Return State Value → Type)
  (witness : ∀ returned, call = .ok (.returned returned) → Evidence returned)

def enrich :=
  MinervaExtract.ResultModel.Dependent.certifyType Evidence (encode call)
    (fun returned actual => witness returned ((encode_return_iff call returned).mp actual))

/-- Evidence erasure restores the complete original call, including returned refusal state. -/
theorem enrich_erases :
    decode (MinervaExtract.ResultModel.Dependent.chain (enrich call Evidence witness)
      (fun certified => .ok (.Ok certified.1))) = call := by
  rw [enrich, MinervaExtract.ResultModel.Dependent.certifyType_erases, decode_encode]

theorem enrich_return (returned : Return State Value)
    (actual : call = .ok (.returned returned)) :
    enrich call Evidence witness = .ok (.Ok ⟨returned, witness returned actual⟩) := by
  exact MinervaExtract.ResultModel.Dependent.certifyType_of_return
    Evidence (encode call) _ returned ((encode_return_iff call returned).mpr actual)

theorem enrich_refusal (refusal : Return State Failure)
    (actual : call = .ok (.refused refusal)) :
    enrich call Evidence witness = .ok (.Err refusal) := by
  subst call
  rfl

end Joint

section Budget

structure Debited (budget : DelayBudget)
    (returned : Return BudgetState (fun _ => Unit)) : Type where
  attempts : returned.index.attempts + 1 = budget.attempts.val
  accepted : returned.index.accepted = budget.accepted.val

def debited (budget : DelayBudget) (returned : Return BudgetState (fun _ => Unit))
    (actual : charge budget = .ok (.returned returned)) : Debited budget returned := by
  have counts : returned.index.attempts + 1 = budget.attempts.val ∧
      returned.index.accepted = budget.accepted.val := by
    by_cases accepted : budget.accepted = 0#u64
    · rw [no_delays_returns_same_budget budget accepted] at actual
      cases actual
    by_cases attempts : budget.attempts = 0#u64
    · rw [no_attempts_returns_same_budget budget accepted attempts] at actual
      cases actual
    obtain ⟨remaining, count, source⟩ :=
      charge_returns_debited_budget budget (by scalar_tac) (by scalar_tac)
    have same := Result.ok.inj (actual.symm.trans source)
    cases Outcome.returned.inj same
    exact ⟨count, rfl⟩
  exact ⟨counts.1, counts.2⟩

def certifiedCharge (budget : DelayBudget) :=
  Joint.enrich (charge budget) (Debited budget) (debited budget)

theorem certifiedCharge_erases (budget : DelayBudget) :
    Joint.decode (MinervaExtract.ResultModel.Dependent.chain (certifiedCharge budget)
      (fun certified => .ok (.Ok certified.1))) = charge budget :=
  Joint.enrich_erases (charge budget) (Debited budget) (debited budget)

theorem certifiedCharge_erases_source (budget : DelayBudget) :
    (do
      let outcome ← Joint.decode
        (MinervaExtract.ResultModel.Dependent.chain (certifiedCharge budget)
          (fun certified => .ok (.Ok certified.1)))
      .ok (loweredBudget outcome)) = DelayBudget.charge_attempt budget := by
  rw [certifiedCharge_erases]
  cases actual : DelayBudget.charge_attempt budget <;>
    simp [charge, actual, budget_return_round_trip]

theorem certifiedCharge_refusal (budget : DelayBudget) (empty : budget.accepted = 0#u64) :
    certifiedCharge budget =
      .ok (.Err ⟨budgetIndex budget, .Delays, ⟨budget, rfl⟩⟩) := by
  exact Joint.enrich_refusal (charge budget) (Debited budget) (debited budget) _
    (no_delays_returns_same_budget budget empty)

end Budget

section Commit

variable {X Report : Type}

/-- Source installation evidence; the receipt's numerical meaning remains a separate premise. -/
structure Installed (prepared : PreparedDelay X Report)
    (returned : Return (CommitState X Report) (fun _ => X × Report)) : Type where
  allowance : returned.index + 1 = prepared.remaining.val
  output : (returned.value, returned.state.val) =
    ((prepared.state, prepared.acceptance),
      {prepared with state := prepared.candidate, remaining := returned.state.val.remaining})

def installed (prepared : PreparedDelay X Report) (available : 0 < prepared.remaining.val)
    (returned : Return (CommitState X Report) (fun _ => X × Report))
    (actual : commit prepared = .ok (.returned returned)) : Installed prepared returned := by
  have specification : returned.index + 1 = prepared.remaining.val ∧
      (returned.value, returned.state.val) =
        ((prepared.state, prepared.acceptance),
          {prepared with state := prepared.candidate, remaining := returned.state.val.remaining}) := by
    obtain ⟨remaining, count, source⟩ := commit_returns_installed_candidate prepared available
    have same := Result.ok.inj (actual.symm.trans source)
    cases Outcome.returned.inj same
    exact ⟨count, rfl⟩
  exact ⟨specification.1, specification.2⟩

def certifiedCommit (prepared : PreparedDelay X Report) (available : 0 < prepared.remaining.val) :=
  Joint.enrich (commit prepared) (Installed prepared) (installed prepared available)

theorem certifiedCommit_erases (prepared : PreparedDelay X Report)
    (available : 0 < prepared.remaining.val) :
    Joint.decode (MinervaExtract.ResultModel.Dependent.chain (certifiedCommit prepared available)
      (fun certified => .ok (.Ok certified.1))) = commit prepared :=
  Joint.enrich_erases (commit prepared) (Installed prepared) (installed prepared available)

theorem certifiedCommit_erases_source (prepared : PreparedDelay X Report)
    (available : 0 < prepared.remaining.val) :
    (do
      let outcome ← Joint.decode
        (MinervaExtract.ResultModel.Dependent.chain (certifiedCommit prepared available)
          (fun certified => .ok (.Ok certified.1)))
      .ok (loweredCommit outcome)) = commit_delay_extraction_root prepared := by
  rw [certifiedCommit_erases]
  cases actual : commit_delay_extraction_root prepared <;>
    simp [commit, actual, commit_return_round_trip]

/-- A supplied candidate predicate transfers to the installed state and its actual receipt. -/
theorem Installed.transfers {prepared : PreparedDelay X Report}
    {returned : Return (CommitState X Report) (fun _ => X × Report)}
    (evidence : Installed prepared returned) (predicate : X → X → Report → Prop)
    (accepted : predicate prepared.state prepared.candidate prepared.acceptance) :
    predicate returned.value.1 returned.state.val.state returned.value.2 := by
  have retired := congrArg (fun output => output.1.1) evidence.output
  have candidate := congrArg (fun output => output.2.state) evidence.output
  have receipt := congrArg (fun output => output.1.2) evidence.output
  rw [retired, candidate, receipt]
  exact accepted

end Commit

end Navier.Verification.CertifiedReturn

/-- info: 'Navier.Verification.CertifiedReturn.Joint.decode_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.decode_encode

/-- info: 'Navier.Verification.CertifiedReturn.Joint.encode_decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.encode_decode

/-- info: 'Navier.Verification.CertifiedReturn.Joint.encode_return_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.encode_return_iff

/-- info: 'Navier.Verification.CertifiedReturn.Joint.enrich_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.enrich_erases

/-- info: 'Navier.Verification.CertifiedReturn.Joint.enrich_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.enrich_return

/-- info: 'Navier.Verification.CertifiedReturn.Joint.enrich_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Joint.enrich_refusal

/-- info: 'Navier.Verification.CertifiedReturn.debited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.debited

/-- info: 'Navier.Verification.CertifiedReturn.certifiedCharge_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.certifiedCharge_erases

/-- info: 'Navier.Verification.CertifiedReturn.certifiedCharge_erases_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.certifiedCharge_erases_source

/-- info: 'Navier.Verification.CertifiedReturn.certifiedCharge_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.certifiedCharge_refusal

/-- info: 'Navier.Verification.CertifiedReturn.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.installed

/-- info: 'Navier.Verification.CertifiedReturn.certifiedCommit_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.certifiedCommit_erases

/-- info: 'Navier.Verification.CertifiedReturn.certifiedCommit_erases_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.certifiedCommit_erases_source

/-- info: 'Navier.Verification.CertifiedReturn.Installed.transfers' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.CertifiedReturn.Installed.transfers
