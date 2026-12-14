import Navier.PublicExecution
import Navier.Verification.PublicErrorReturn

/-! The public owner and its checked evidence travel in the same dependent return. -/

namespace Navier.Verification.PublicReturn

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open MinervaExtract Navier.SourceProofs

variable [PublicTypes] [PublicOperations]

abbrev Owner := Simulation × InventoryBudget
abbrev Value := CheckedReturn.Value
abbrev Computation := ResultModel.State.Computation Value HybridError Owner

def project (owner : Owner) : CheckedReturn.Owner := (owner.1.state, owner.1.budget, owner.2)

def restoreOwner (initial : Owner) (returned : CheckedReturn.Owner) : Owner :=
  ({ initial.1 with state := returned.1, budget := returned.2.1 }, returned.2.2)

/-- Every owner field outside the checked state and delay budget is retained. -/
def Framed (initial returned : Owner) : Prop :=
  returned.1 = { initial.1 with state := returned.1.state, budget := returned.1.budget }

structure Installed (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : Value × Owner) : Type where
  frame : Framed initial returned.2
  checked : CheckedReturn.Installed (project initial) policy (returned.1, project returned.2)

structure Refused (initial : Owner) (policy : Policy.AdmittedPolicy) (returned : HybridError × Owner) : Type where
  frame : Framed initial returned.2
  checked : PublicErrorReturn.Refused (project initial) initial.1.model.cells policy (returned.1, project returned.2)

abbrev Certified (initial : Owner) (policy : Policy.AdmittedPolicy) :=
  ResultModel.Dependent.Computation (Sigma (Installed initial policy)) (Sigma (Refused initial policy))

def lift (initial : Owner) (policy : Policy.AdmittedPolicy)
    (result : CheckedReturn.Certified (project initial) initial.1.model.cells policy HybridError) : Certified initial policy :=
  match result with
  | .ok (.Ok returned) =>
    ok (.Ok ⟨(returned.1.1, restoreOwner initial returned.1.2), ⟨rfl, returned.2⟩⟩)
  | .ok (.Err returned) =>
    ok (.Err ⟨(PublicError.label returned.1.1, restoreOwner initial returned.1.2),
      ⟨rfl, ⟨returned.1.1, rfl, returned.2⟩⟩⟩)
  | .fail error => .fail error
  | .div => .div

def certifiedRun (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy) : Certified initial policy :=
  lift initial policy
    (CheckedReturn.certifiedRun PublicExecution.Preflight PublicExecution.Build (project initial) initial.1.model.cells policy
      target (initial.1.model, initial.1.initial_inventory, initial.1.tolerance))

def erase (initial : Owner) (policy : Policy.AdmittedPolicy) (result : Certified initial policy) : Computation :=
  ResultModel.State.restore (ResultModel.Dependent.mapError Sigma.fst
    (ResultModel.Dependent.chain result (fun returned => ok (.Ok returned.1))))

omit [PublicOperations] in
theorem lift_erases (initial : Owner) (policy : Policy.AdmittedPolicy)
    (result : CheckedReturn.Certified (project initial) initial.1.model.cells policy HybridError) :
    erase initial policy (lift initial policy result) = (do
      let returned ← CheckedReturn.erase (project initial) initial.1.model.cells policy result
      ok (PublicExecution.frame initial.1 returned)) := by
  cases result with
  | ok decision => cases decision <;> rfl
  | fail _ => rfl
  | div => rfl

theorem certifiedRun_erases (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy) :
    erase initial policy (certifiedRun initial target policy) =
      Simulation.advance_until_checked initial.1 target policy.val initial.2 := by
  rw [PublicExecution.source_eq]
  unfold certifiedRun
  rw [lift_erases, CheckedReturn.certifiedRun_erases]
  rfl

omit [PublicOperations] in
theorem erase_success (initial : Owner) (policy : Policy.AdmittedPolicy) (result : Certified initial policy)
    (value : Value) (owner : Owner) :
    erase initial policy result = ok (.Ok value, owner) ↔
      ∃ evidence, result = ok (.Ok ⟨(value, owner), evidence⟩) := by
  cases result with
  | ok decision =>
    cases decision with
    | Err _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]
    | Ok returned =>
      rcases returned with ⟨⟨value', owner'⟩, evidence⟩
      simp only [erase, ResultModel.Dependent.chain, ResultModel.Dependent.mapError,
        ResultModel.State.restore, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨evidence, rfl⟩
      · rintro ⟨_, equal⟩; cases equal; exact ⟨rfl, rfl⟩
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]

omit [PublicOperations] in
theorem erase_refusal (initial : Owner) (policy : Policy.AdmittedPolicy) (result : Certified initial policy)
    (error : HybridError) (owner : Owner) :
    erase initial policy result = ok (.Err error, owner) ↔
      ∃ evidence, result = ok (.Err ⟨(error, owner), evidence⟩) := by
  cases result with
  | ok decision =>
    cases decision with
    | Ok _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]
    | Err returned =>
      rcases returned with ⟨⟨error', owner'⟩, evidence⟩
      simp only [erase, ResultModel.Dependent.chain, ResultModel.Dependent.mapError,
        ResultModel.State.restore, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨evidence, rfl⟩
      · rintro ⟨_, equal⟩; cases equal; exact ⟨rfl, rfl⟩
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.mapError, ResultModel.Dependent.chain]

theorem certifiedRun_success (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (value : Value) (owner : Owner) :
    Simulation.advance_until_checked initial.1 target policy.val initial.2 = ok (.Ok value, owner) ↔
      ∃ evidence, certifiedRun initial target policy = ok (.Ok ⟨(value, owner), evidence⟩) := by
  rw [← certifiedRun_erases, erase_success]

theorem certifiedRun_refusal (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (error : HybridError) (owner : Owner) :
    Simulation.advance_until_checked initial.1 target policy.val initial.2 = ok (.Err error, owner) ↔
      ∃ evidence, certifiedRun initial target policy = ok (.Err ⟨(error, owner), evidence⟩) := by
  rw [← certifiedRun_erases, erase_refusal]

theorem certifiedRun_failure (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy)
    (error : Aeneas.Std.Error) :
    certifiedRun initial target policy = .fail error ↔
      Simulation.advance_until_checked initial.1 target policy.val initial.2 = .fail error := by
  rw [← certifiedRun_erases]
  cases result : certifiedRun initial target policy with
  | ok inner => cases inner <;> simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]

theorem certifiedRun_divergence (initial : Owner) (target : F64) (policy : Policy.AdmittedPolicy) :
    certifiedRun initial target policy = .div ↔
      Simulation.advance_until_checked initial.1 target policy.val initial.2 = .div := by
  rw [← certifiedRun_erases]
  cases result : certifiedRun initial target policy with
  | ok inner => cases inner <;> simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | fail _ => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]
  | div => simp [erase, ResultModel.State.restore, ResultModel.Dependent.chain, ResultModel.Dependent.mapError]

end Navier.Verification.PublicReturn

/-- info: 'Navier.Verification.PublicReturn.lift_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.lift_erases

/-- info: 'Navier.Verification.PublicReturn.certifiedRun_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.certifiedRun_erases

/-- info: 'Navier.Verification.PublicReturn.erase_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.erase_success

/-- info: 'Navier.Verification.PublicReturn.erase_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.erase_refusal

/-- info: 'Navier.Verification.PublicReturn.certifiedRun_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.certifiedRun_success

/-- info: 'Navier.Verification.PublicReturn.certifiedRun_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.certifiedRun_refusal

/-- info: 'Navier.Verification.PublicReturn.certifiedRun_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.certifiedRun_failure

/-- info: 'Navier.Verification.PublicReturn.certifiedRun_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicReturn.certifiedRun_divergence
