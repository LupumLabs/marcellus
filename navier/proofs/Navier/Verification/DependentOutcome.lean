import ResultModel.Dependent

/-! Attach evidence to both ordinary branches without changing raw outcomes. -/

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel

namespace Navier.Verification.DependentOutcome

def certify {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation A E)
    (success : ∀ value, call = ok (.Ok value) → P value)
    (failure : ∀ refusal, call = ok (.Err refusal) → Q refusal) :
    Dependent.Computation (Sigma P) (Sigma Q) :=
  match call with
  | .ok (.Ok value) => .ok (.Ok ⟨value, success value rfl⟩)
  | .ok (.Err refusal) => .ok (.Err ⟨refusal, failure refusal rfl⟩)
  | .fail error => .fail error
  | .div => .div

theorem certify_agrees {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation A E)
    (success : ∀ value, call = ok (.Ok value) → P value)
    (failure : ∀ refusal, call = ok (.Err refusal) → Q refusal) :
    Dependent.mapError (fun refusal => refusal.1) (certify call success failure) =
      Dependent.certifyType P call success := by
  cases call with
  | ok outcome => cases outcome <;> rfl
  | fail _ => rfl
  | div => rfl

theorem certify_success {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation A E)
    (success : ∀ value, call = ok (.Ok value) → P value)
    (failure : ∀ refusal, call = ok (.Err refusal) → Q refusal)
    (value : A) (actual : call = ok (.Ok value)) :
    certify call success failure = ok (.Ok ⟨value, success value actual⟩) := by
  subst call
  rfl

theorem certify_refusal {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation A E)
    (success : ∀ value, call = ok (.Ok value) → P value)
    (failure : ∀ refusal, call = ok (.Err refusal) → Q refusal)
    (refusal : E) (actual : call = ok (.Err refusal)) :
    certify call success failure = ok (.Err ⟨refusal, failure refusal actual⟩) := by
  subst call
  rfl

def erase {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation (Sigma P) (Sigma Q)) : Dependent.Computation A E :=
  Dependent.mapError (fun refusal => refusal.1)
    (Dependent.chain call (fun value => ok (.Ok value.1)))

theorem certify_erases {A E : Type} {P : A → Type} {Q : E → Type}
    (call : Dependent.Computation A E)
    (success : ∀ value, call = ok (.Ok value) → P value)
    (failure : ∀ refusal, call = ok (.Err refusal) → Q refusal) :
    erase (certify call success failure) = call := by
  unfold erase
  rw [Dependent.mapError_chain, certify_agrees]
  exact Dependent.certifyType_erases _ _ _

end Navier.Verification.DependentOutcome

/-- info: 'Navier.Verification.DependentOutcome.certify_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.DependentOutcome.certify_agrees

/-- info: 'Navier.Verification.DependentOutcome.certify_success' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.DependentOutcome.certify_success

/-- info: 'Navier.Verification.DependentOutcome.certify_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.DependentOutcome.certify_refusal

/-- info: 'Navier.Verification.DependentOutcome.certify_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Verification.DependentOutcome.certify_erases
