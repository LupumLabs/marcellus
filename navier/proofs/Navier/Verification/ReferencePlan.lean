import Navier.Endpoint.PreparedPlan
import Navier.Verification.ReferenceHistory

/-! Prepared integer operands supply endpoint evidence for their actual checked contact. -/

namespace Navier.Verification.ReferencePlan

open NavierSource NavierSource.hybrid
open Navier.SourceProofs Navier.Endpoint
open scoped NNReal

variable [PublicTypes] [PublicOperations]

noncomputable section

def prepared {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring) {plan : Uniformization.Plan bound.request}
    (operands : Uniformization.PreparedPlan plan) :
    ReferenceHistory.Local ring policy initial owner target value where
  contact := contact
  bound := bound
  radius := ⟨operands.upper, by rw [operands.upper_eq]; exact_mod_cast plan.upper_nonnegative⟩
  within := operands.error_upper

theorem prepared_radius {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring) {plan : Uniformization.Plan bound.request}
    (operands : Uniformization.PreparedPlan plan) :
    ((prepared bound operands).radius : ℝ) = (operands.upper : ℝ) := rfl

def uniformized {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring) (plan : Uniformization.Plan bound.request) :
    ReferenceHistory.Local ring policy initial owner target value :=
  prepared bound (plan.prepare (Uniformization.ScaleEncoding.canonical plan.scale plan.scale_positive))

theorem uniformized_radius {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring) (plan : Uniformization.Plan bound.request) :
    ((uniformized bound plan).radius : ℝ) = (plan.upper : ℝ) := by
  change ((plan.prepare _).upper : ℝ) = _
  rw [Uniformization.PreparedPlan.upper_eq]

theorem uniformized_integer_radius {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring) (plan : Uniformization.Plan bound.request) :
    ((uniformized bound plan).radius : ℝ) = (plan.integerUpper : ℝ) := by
  rw [plan.integerUpper_eq]
  exact uniformized_radius bound plan

def stationary {initial owner : Caller.Owner} {policy : Policy.AdmittedPolicy} {value : Caller.Value}
    {contact : ObservedCaller.Contact initial policy value owner} {target : F64} {ring : Ring}
    (bound : ReferenceContact.Bound contact target ring)
    (fixed : ring.generator bound.request.source.real = 0) :
    ReferenceHistory.Local ring policy initial owner target value where
  contact := contact
  bound := bound
  radius := ⟨bound.request.candidate.rationalDistance bound.request.source, by
    exact_mod_cast (show 0 ≤ bound.request.candidate.rationalDistance bound.request.source from
      Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩
  within := (bound.request.stationary_error fixed).le

end
end Navier.Verification.ReferencePlan

/-- info: 'Navier.Verification.ReferencePlan.uniformized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.uniformized

/-- info: 'Navier.Verification.ReferencePlan.uniformized_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.uniformized_radius

/-- info: 'Navier.Verification.ReferencePlan.stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.stationary

/-- info: 'Navier.Verification.ReferencePlan.uniformized_integer_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.uniformized_integer_radius

/-- info: 'Navier.Verification.ReferencePlan.prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.prepared

/-- info: 'Navier.Verification.ReferencePlan.prepared_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ReferencePlan.prepared_radius
