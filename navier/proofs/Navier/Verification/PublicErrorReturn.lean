import Navier.PublicError
import Navier.Verification.CheckedReturn

/-! Public error labels retain their internal cause and exact returned owner. -/

namespace Navier.Verification.PublicErrorReturn

open Aeneas Aeneas.Std Result
open NavierSource.hybrid
open MinervaExtract Navier.SourceProofs CheckedReturn

abbrev Computation := ResultModel.State.Computation Value HybridError Owner

/-- Compose the actual converter with a selected checked return, not the full public caller. -/
def expose : CheckedReturn.Computation HybridError → Computation
  | .ok (.Ok value, owner) => ok (.Ok value, owner)
  | .ok (.Err error, owner) => do
    let converted ← HybridError.from_checked error
    ok (.Err converted, owner)
  | .fail error => .fail error
  | .div => .div

theorem expose_source (result : CheckedReturn.Computation HybridError) :
    expose result = ResultModel.State.restore (ResultModel.Dependent.mapError
      (fun returned => (PublicError.label returned.1, returned.2)) (ResultModel.State.normalize result)) := by
  cases result with
  | ok pair =>
    rcases pair with ⟨decision, owner⟩
    cases decision <;> simp [expose, PublicError.from_checked_spec,
      ResultModel.State.normalize, ResultModel.State.restore, ResultModel.Dependent.mapError]
  | fail _ => rfl
  | div => rfl

theorem expose_success (result : CheckedReturn.Computation HybridError) (value : Value) (owner : Owner) :
    expose result = ok (.Ok value, owner) ↔ result = ok (.Ok value, owner) := by
  cases result with
  | ok pair => rcases pair with ⟨decision, owner⟩; cases decision <;> simp [expose, PublicError.from_checked_spec]
  | fail _ => simp [expose]
  | div => simp [expose]

theorem expose_refusal (result : CheckedReturn.Computation HybridError) (error : HybridError) (owner : Owner) :
    expose result = ok (.Err error, owner) ↔
      ∃ cause, result = ok (.Err cause, owner) ∧ PublicError.label cause = error := by
  cases result with
  | ok pair => rcases pair with ⟨decision, owner⟩; cases decision <;> simp [expose, PublicError.from_checked_spec, and_comm]
  | fail _ => simp [expose]
  | div => simp [expose]

theorem expose_failure (result : CheckedReturn.Computation HybridError) (error : Aeneas.Std.Error) :
    expose result = .fail error ↔ result = .fail error := by
  cases result with
  | ok pair => rcases pair with ⟨decision, owner⟩; cases decision <;> simp [expose, PublicError.from_checked_spec]
  | fail _ => simp [expose]
  | div => simp [expose]

theorem expose_divergence (result : CheckedReturn.Computation HybridError) :
    expose result = .div ↔ result = .div := by
  cases result with
  | ok pair => rcases pair with ⟨decision, owner⟩; cases decision <;> simp [expose, PublicError.from_checked_spec]
  | fail _ => simp [expose]
  | div => simp [expose]

/-- A public label alone cannot determine the reached work stage. -/
structure Refused (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)
    (returned : HybridError × Owner) : Type where
  cause : CheckedReturn.Error HybridError
  exposed : PublicError.label cause = returned.1
  evidence : CheckedReturn.Refused initial cells policy (cause, returned.2)

variable (initial : Owner) (cells : Usize) (policy : Policy.AdmittedPolicy)

def exposeRefusal (returned : Sigma (CheckedReturn.Refused (E := HybridError) initial cells policy)) :
    Sigma (Refused initial cells policy) :=
  ⟨(PublicError.label returned.1.1, returned.1.2), returned.1.1, rfl, returned.2⟩

abbrev Certified :=
  ResultModel.Dependent.Computation (Sigma (Installed initial policy)) (Sigma (Refused initial cells policy))

def certify (result : CheckedReturn.Certified initial cells policy HybridError) : Certified initial cells policy :=
  ResultModel.Dependent.mapError (exposeRefusal initial cells policy) result

def erase (result : Certified initial cells policy) : Computation :=
  ResultModel.State.restore (ResultModel.Dependent.mapError Sigma.fst
    (ResultModel.Dependent.chain result (fun returned => ok (.Ok returned.1))))

theorem erase_exposes (result : CheckedReturn.Certified initial cells policy HybridError) :
    erase initial cells policy (certify initial cells policy result) =
      expose (CheckedReturn.erase initial cells policy result) := by
  cases result with
  | ok decision =>
    cases decision <;> simp [erase, certify, exposeRefusal, CheckedReturn.erase, expose,
      PublicError.from_checked_spec, ResultModel.State.restore, ResultModel.Dependent.mapError,
      ResultModel.Dependent.chain]
  | fail _ => rfl
  | div => rfl

variable {Builder Preflight Build : Type}
variable (pre : core.ops.function.FnOnce Preflight State (core.result.Result Builder HybridError))
  (num : core.ops.function.FnOnce Build (Builder × State) (core.result.Result (State × Acceptance) HybridError))
  (preflight : Preflight) (build : Build)

theorem certifiedRun_erases :
    erase initial cells policy (certify initial cells policy
      (CheckedReturn.certifiedRun pre num initial cells policy preflight build)) =
      expose (run pre num initial cells policy preflight build) := by
  rw [erase_exposes, CheckedReturn.certifiedRun_erases]

theorem refusal_supported (error : HybridError) (owner : Owner)
    (actual : expose (run pre num initial cells policy preflight build) = ok (.Err error, owner)) :
    Nonempty (Refused initial cells policy (error, owner)) := by
  obtain ⟨cause, returned, exposed⟩ := (expose_refusal _ error owner).mp actual
  exact ⟨⟨cause, exposed, CheckedReturn.refused pre num initial cells policy preflight build (cause, owner)
    ((ResultModel.State.normalize_refusal _ cause owner).mpr returned)⟩⟩

end Navier.Verification.PublicErrorReturn

/-- info: 'Navier.Verification.PublicErrorReturn.expose_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.expose_source

/-- info: 'Navier.Verification.PublicErrorReturn.expose_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.expose_success

/-- info: 'Navier.Verification.PublicErrorReturn.expose_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.expose_refusal

/-- info: 'Navier.Verification.PublicErrorReturn.expose_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.expose_failure

/-- info: 'Navier.Verification.PublicErrorReturn.expose_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.expose_divergence

/-- info: 'Navier.Verification.PublicErrorReturn.erase_exposes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.erase_exposes

/-- info: 'Navier.Verification.PublicErrorReturn.certifiedRun_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.certifiedRun_erases

/-- info: 'Navier.Verification.PublicErrorReturn.refusal_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PublicErrorReturn.refusal_supported
