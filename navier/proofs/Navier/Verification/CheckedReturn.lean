import ResultModel.StateDependent
import Navier.CheckedRefusal

/-! The actual checked caller inhabits Minerva's state-result carrier directly. -/

namespace Navier.Verification.CheckedReturn

open Aeneas Aeneas.Std Result
open NavierSource.hybrid NavierSource.inventory
open MinervaExtract
open Navier.SourceProofs

abbrev Owner := State × DelayBudget × InventoryBudget
abbrev Value := State × InventoryAcceptance
abbrev Error (E : Type) := delay.CheckedPreparationError E
abbrev Computation (E : Type) := ResultModel.State.Computation Value (Error E) Owner

variable {Builder E Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder E))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) E))
  (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
  (preflight : Preflight) (build : Build)

def run : Computation E :=
  delay.execute_checked_delay pre num initial.1 initial.2.1 cells policy.val initial.2.2 preflight build

theorem run_source :
    run pre num initial cells policy preflight build =
      delay.execute_checked_delay pre num initial.1 initial.2.1 cells policy.val initial.2.2 preflight build := rfl

/-- Evidence is indexed by the receipt and its exact returned owner, including checker work. -/
structure Installed (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : Value × Owner) : Type where
  retired : returned.1.1 = initial.1
  attempts : returned.2.2.1.attempts.val + 1 = initial.2.1.attempts.val
  accepted : returned.2.2.1.accepted.val + 1 = initial.2.1.accepted.val
  checks : returned.2.2.2.remaining.val + 1 = initial.2.2.remaining.val
  inventory : Policy.Accepted policy.val (Adapter.words (Construction.buffer initial.1))
    (Adapter.words (Construction.buffer returned.2.1)) returned.1.2.inventory

def installed (returned : Value × Owner)
    (actual : ResultModel.State.normalize (run pre num initial cells policy preflight build) = ok (.Ok returned)) :
    Installed initial policy returned := by
  have source := (ResultModel.State.normalize_success _ returned.1 returned.2).mp actual
  rcases returned with ⟨⟨retired, receipt⟩, state, budget, checks⟩
  have specification := CheckedExecution.success_spec pre num initial.1 initial.2.1 cells policy
    initial.2.2 preflight build retired receipt state budget checks source
  exact ⟨specification.1, specification.2.1, specification.2.2.1,
    specification.2.2.2.1, specification.2.2.2.2⟩

structure Refused (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (returned : Error E × Owner) : Type where
  frame : CheckedRefusal.Frame initial.1 initial.2.1 cells policy.val initial.2.2 returned.1
    returned.2.1 returned.2.2.1 returned.2.2.2

def refused (returned : Error E × Owner)
    (actual : ResultModel.State.normalize (run pre num initial cells policy preflight build) = ok (.Err returned)) :
    Refused initial cells policy returned := by
  have source := (ResultModel.State.normalize_refusal _ returned.1 returned.2).mp actual
  exact ⟨CheckedRefusal.refusal_spec pre num initial.1 initial.2.1 cells policy initial.2.2 preflight build
    returned.1 returned.2.1 returned.2.2.1 returned.2.2.2 source⟩

abbrev Certified (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy) (E : Type) :=
  ResultModel.Dependent.Computation (Sigma (Installed initial policy)) (Sigma (Refused (E := E) initial cells policy))

/-- Both ordinary branches carry evidence indexed by their actual value and owner. -/
def certifiedRun : Certified initial cells policy E :=
  match actual : run pre num initial cells policy preflight build with
  | .ok (.Ok value, owner) => ok (.Ok ⟨(value, owner), installed pre num initial cells policy preflight build
      (value, owner) ((ResultModel.State.normalize_success _ value owner).mpr actual)⟩)
  | .ok (.Err error, owner) => ok (.Err ⟨(error, owner), refused pre num initial cells policy preflight build
      (error, owner) ((ResultModel.State.normalize_refusal _ error owner).mpr actual)⟩)
  | .fail error => .fail error
  | .div => .div

def erase (result : Certified initial cells policy E) : Computation E :=
  ResultModel.State.restore (ResultModel.Dependent.mapError Sigma.fst
    (ResultModel.Dependent.chain result (fun returned => ok (.Ok returned.1))))

theorem certifiedRun_erases :
    erase initial cells policy (certifiedRun pre num initial cells policy preflight build) =
      run pre num initial cells policy preflight build := by
  unfold certifiedRun
  split <;> rename_i actual <;> exact actual.symm

theorem certifiedRun_success (value : Value) (owner : Owner) :
    run pre num initial cells policy preflight build = ok (.Ok value, owner) ↔
      ∃ evidence, certifiedRun pre num initial cells policy preflight build = ok (.Ok ⟨(value, owner), evidence⟩) := by
  constructor
  · intro actual
    unfold certifiedRun
    split <;> rename_i selected <;> cases selected.symm.trans actual
    exact ⟨_, rfl⟩
  · rintro ⟨evidence, actual⟩
    rw [← certifiedRun_erases, actual]
    rfl

theorem certifiedRun_refusal (error : Error E) (owner : Owner) :
    run pre num initial cells policy preflight build = ok (.Err error, owner) ↔
      ∃ evidence, certifiedRun pre num initial cells policy preflight build = ok (.Err ⟨(error, owner), evidence⟩) := by
  constructor
  · intro actual
    unfold certifiedRun
    split <;> rename_i selected <;> cases selected.symm.trans actual
    exact ⟨_, rfl⟩
  · rintro ⟨evidence, actual⟩
    rw [← certifiedRun_erases, actual]
    rfl

theorem certifiedRun_failure (error : Aeneas.Std.Error) :
    certifiedRun pre num initial cells policy preflight build = .fail error ↔
      run pre num initial cells policy preflight build = .fail error := by
  rw [← certifiedRun_erases pre num initial cells policy preflight build]
  cases result : certifiedRun pre num initial cells policy preflight build with
  | ok inner => cases inner <;> simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]

theorem certifiedRun_divergence :
    certifiedRun pre num initial cells policy preflight build = .div ↔
      run pre num initial cells policy preflight build = .div := by
  rw [← certifiedRun_erases pre num initial cells policy preflight build]
  cases result : certifiedRun pre num initial cells policy preflight build with
  | ok inner => cases inner <;> simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]

/-- Erasure commutes with a continuation that uses the actual installed state and all three credits. -/
theorem continuation_erases {B : Type}
    (next : Sigma (Installed initial policy) → ResultModel.Dependent.Computation B (Error E × Owner))
    (sourceNext : Value → Owner → ResultModel.Dependent.Computation B (Error E × Owner))
    (agrees : ∀ returned, next returned = sourceNext returned.1.1 returned.1.2) :
    ResultModel.Dependent.chain
        (ResultModel.Dependent.mapError Sigma.fst (certifiedRun pre num initial cells policy preflight build)) next =
      ResultModel.Dependent.chain (ResultModel.State.normalize (run pre num initial cells policy preflight build))
        (fun returned => sourceNext returned.1 returned.2) := by
  unfold certifiedRun
  split <;> rename_i actual
  · conv_rhs => rw [actual]
    exact agrees _
  · conv_rhs => rw [actual]
    rfl
  · conv_rhs => rw [actual]
    rfl
  · conv_rhs => rw [actual]
    rfl

/-- Ordinary fibres retain installation or refusal evidence for the exact returned owner. -/
def Evidence (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy) : Computation E → Type
  | .ok (.Ok value, owner) => Installed initial policy (value, owner)
  | .ok (.Err error, owner) => Refused initial cells policy (error, owner)
  | _ => Unit

def evidence : Evidence initial cells policy (run pre num initial cells policy preflight build) :=
  match actual : run pre num initial cells policy preflight build with
  | .ok (.Ok value, owner) => installed pre num initial cells policy preflight build (value, owner)
      ((ResultModel.State.normalize_success _ value owner).mpr actual)
  | .ok (.Err error, owner) => refused pre num initial cells policy preflight build (error, owner)
      ((ResultModel.State.normalize_refusal _ error owner).mpr actual)
  | .fail _ => ()
  | .div => ()

/-- Result types may depend on the actual return and its installation evidence. -/
theorem extend_erases {V : Type}
    {B : (r : Computation E) → Evidence initial cells policy r → Type}
    (next : ∀ value owner (proof : Installed initial policy (value, owner)),
      ResultModel.State.Computation (B (ok (.Ok value, owner)) proof) (Error E) Owner)
    (observe : ∀ r proof, B r proof → V)
    (sourceNext : Value → Owner → ResultModel.State.Computation V (Error E) Owner)
    (agrees : ∀ value owner proof,
      ResultModel.State.mapValue (observe (ok (.Ok value, owner)) proof) (next value owner proof) =
        sourceNext value owner) :
    ResultModel.State.mapValue
        (observe (run pre num initial cells policy preflight build) (evidence pre num initial cells policy preflight build))
        (ResultModel.State.extendTail (T := Evidence initial cells policy) next
          (run pre num initial cells policy preflight build) (evidence pre num initial cells policy preflight build)) =
      ResultModel.State.chain (run pre num initial cells policy preflight build) sourceNext :=
  ResultModel.State.extendTail_erases next observe sourceNext agrees _ _

end Navier.Verification.CheckedReturn

/-- info: 'Navier.Verification.CheckedReturn.run_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.run_source

/-- info: 'Navier.Verification.CheckedReturn.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.installed

/-- info: 'Navier.Verification.CheckedReturn.certifiedRun_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.certifiedRun_erases

/-- info: 'Navier.Verification.CheckedReturn.certifiedRun_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.certifiedRun_success

/-- info: 'Navier.Verification.CheckedReturn.certifiedRun_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.certifiedRun_refusal

/-- info: 'Navier.Verification.CheckedReturn.certifiedRun_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.certifiedRun_failure

/-- info: 'Navier.Verification.CheckedReturn.certifiedRun_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.certifiedRun_divergence

/-- info: 'Navier.Verification.CheckedReturn.continuation_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.continuation_erases

/-- info: 'Navier.Verification.CheckedReturn.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.evidence

/-- info: 'Navier.Verification.CheckedReturn.extend_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.extend_erases

/-- info: 'Navier.Verification.CheckedReturn.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.CheckedReturn.refused
