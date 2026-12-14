import Navier.Verification.CausalCaller
import Navier.Verification.ReferenceHistory

/-! The fixed-driver comparison and physical history share one actual caller execution. -/

namespace Navier.Verification.PairedCaller

open Aeneas Aeneas.Std Result
open NavierSource NavierSource.hybrid NavierSource.inventory
open Navier.SourceProofs Navier.Endpoint ReferenceHistory
open scoped NNReal

variable [PublicTypes] [PublicOperations]

/-- Only a reached continuation requires an observation or key agreement witness. -/
def AtContinuation (predicate : InventoryAcceptance → Caller.Owner → Prop)
    {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} : Caller.Run plan initial policy returned → Prop
  | .refused _ => True
  | .stopped _ _ => True
  | .continued (value := value) (middle := middle) _ _ _ => predicate value.2 middle

theorem AtContinuation.reached {predicate : InventoryAcceptance → Caller.Owner → Prop}
    {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned)
    (agreement : AtContinuation predicate run) (value : Caller.Value) (owner : Caller.Owner)
    (actual : Caller.call initial plan.first policy = ok (.Ok value, owner))
    (ready : Caller.permitted value.2 owner = true) : predicate value.2 owner := by
  cases run with
  | refused first => simp [first] at actual
  | @stopped prior middle first stop =>
    have same : (prior, middle) = (value, owner) := by simpa using first.symm.trans actual
    cases same
    simp [stop] at ready
  | @continued prior middle second first _ _ =>
    have same : (prior, middle) = (value, owner) := by simpa using first.symm.trans actual
    cases same
    exact agreement

def KeyAgreement {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned) : Prop :=
  AtContinuation (fun receipt owner => CausalCaller.actualRead receipt owner = true ∨ plan.exact = plan.inexact) run

def ReadAgreement {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned) : Prop :=
  AtContinuation (fun receipt owner => CausalCaller.actualRead receipt owner = true) run

theorem ReadAgreement.keys {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned) (agreement : ReadAgreement run) :
    KeyAgreement run := by
  cases run with
  | refused _ => trivial
  | stopped _ _ => trivial
  | continued _ _ _ => exact Or.inl agreement

theorem reference_project {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned) (agreement : KeyAgreement run) :
    CausalCaller.project (CausalCaller.run CausalCaller.native plan CausalCaller.referenceRead initial policy) =
      ok (CausalCaller.view returned) := by
  have matching := CausalCaller.run_project CausalCaller.native plan CausalCaller.actualRead
    CausalCaller.referenceRead initial policy (fun value owner actual ready =>
      (CausalCaller.next_eq_iff _ _ _ _).mpr (AtContinuation.reached run agreement value owner actual ready))
  rw [CausalCaller.native_source, run.source] at matching
  exact matching.symm

theorem reference_return {plan : continuation.DelayPlan} {initial : Caller.Owner} {policy : InventoryPolicy}
    {returned : Caller.Returned} (run : Caller.Run plan initial policy returned) (agreement : ReadAgreement run) :
    CausalCaller.run CausalCaller.native plan CausalCaller.referenceRead initial policy = ok returned := by
  have matching := CausalCaller.run_eq CausalCaller.native plan CausalCaller.actualRead
    CausalCaller.referenceRead initial policy (AtContinuation.reached run agreement)
  rw [CausalCaller.native_source, run.source] at matching
  exact matching.symm

noncomputable section

theorem paired {ring : Ring} {plan : continuation.DelayPlan} {initial : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {returned : Caller.Returned} (run : Caller.Run plan initial policy.val returned)
    (evidence : Evidence (ring := ring) run) (agreement : KeyAgreement run) (source : FieldAt ring initial)
    (reference : Endpoint.State ring) (radius : ℝ≥0) (within : distance source.val.real reference ≤ radius) :
    continuation.DelayPlan.execute plan initial.1 policy.val initial.2 = ok returned ∧
      CausalCaller.project (CausalCaller.run CausalCaller.native plan CausalCaller.referenceRead initial policy.val) =
        ok (CausalCaller.view returned) ∧
      distance (Evidence.post run evidence source).target.val.real
        (ring.endpoint (Evidence.duration run evidence) reference) ≤ radius + Evidence.radius run evidence :=
  ⟨run.source, reference_project run agreement, Evidence.error run evidence source reference radius within⟩

theorem failure_after_first {ring : Ring} {plan : continuation.DelayPlan} {initial middle : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    (accepted : Local ring policy initial middle plan.first value) (source : FieldAt ring initial)
    (reference : Endpoint.State ring) (radius : ℝ≥0) (within : distance source.val.real reference ≤ radius)
    (error : Aeneas.Std.Error) (ready : Caller.permitted value.2 middle = true)
    (second : Caller.call middle (Caller.selected plan value.2 middle) policy.val = .fail error) :
    continuation.DelayPlan.execute plan initial.1 policy.val initial.2 = .fail error ∧
      distance (accepted.post source).target.val.real (ring.endpoint accepted.duration reference) ≤
        radius + accepted.radius := by
  refine ⟨(CausalCaller.native_failure_after_first plan initial middle policy value error
    accepted.bound.actual ready second).1, ?_⟩
  have bound := (accepted.post source).error reference radius within
  rwa [Local.post_elapsed, Local.post_radius] at bound

theorem divergence_after_first {ring : Ring} {plan : continuation.DelayPlan} {initial middle : Caller.Owner}
    {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    (accepted : Local ring policy initial middle plan.first value) (source : FieldAt ring initial)
    (reference : Endpoint.State ring) (radius : ℝ≥0) (within : distance source.val.real reference ≤ radius)
    (ready : Caller.permitted value.2 middle = true)
    (second : Caller.call middle (Caller.selected plan value.2 middle) policy.val = .div) :
    continuation.DelayPlan.execute plan initial.1 policy.val initial.2 = .div ∧
      distance (accepted.post source).target.val.real (ring.endpoint accepted.duration reference) ≤
        radius + accepted.radius := by
  refine ⟨(CausalCaller.native_divergence_after_first plan initial middle policy value
    accepted.bound.actual ready second).1, ?_⟩
  have bound := (accepted.post source).error reference radius within
  rwa [Local.post_elapsed, Local.post_radius] at bound

end
end Navier.Verification.PairedCaller

/-- info: 'Navier.Verification.PairedCaller.AtContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.AtContinuation

/-- info: 'Navier.Verification.PairedCaller.AtContinuation.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.AtContinuation.reached

/-- info: 'Navier.Verification.PairedCaller.KeyAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.KeyAgreement

/-- info: 'Navier.Verification.PairedCaller.ReadAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.ReadAgreement

/-- info: 'Navier.Verification.PairedCaller.ReadAgreement.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.ReadAgreement.keys

/-- info: 'Navier.Verification.PairedCaller.reference_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.reference_project

/-- info: 'Navier.Verification.PairedCaller.reference_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.reference_return

/-- info: 'Navier.Verification.PairedCaller.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.paired

/-- info: 'Navier.Verification.PairedCaller.failure_after_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.failure_after_first

/-- info: 'Navier.Verification.PairedCaller.divergence_after_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.PairedCaller.divergence_after_first
