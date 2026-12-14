import Navier.Endpoint.IntegerVectors
import Navier.Endpoint.IntegerPlan

/-! The integer center and its error bound retain the plan's actual request. -/

namespace Navier.Endpoint.Uniformization

theorem Plan.source_bounded {request : Request} (plan : Plan request) : ∀ i, plan.source i ≤ 1 := by
  intro i
  exact (Finset.single_le_sum (fun j _ => plan.source_nonnegative j) (Finset.mem_univ i)).trans plan.source_normalized

def Plan.integerRun {request : Request} (plan : Plan request) :
    IntegerState plan.grid plan.kernel (requestStiffness request) plan.tail.degree :=
  plan.grid.integerRun plan.kernel (requestStiffness request) plan.stiffnessEncoding
    plan.source plan.source_nonnegative plan.source_bounded plan.tail.degree

theorem Plan.integerRun_eq {request : Request} (plan : Plan request) :
    plan.integerRun.weights = plan.run.weights ∧
    plan.integerRun.propagatedValue = plan.run.vectors.propagated ∧
    plan.integerRun.centerValue = plan.run.vectors.center :=
  plan.grid.integerRun_eq plan.kernel (requestStiffness request) plan.stiffnessEncoding
    plan.source plan.source_nonnegative plan.source_bounded plan.tail.degree

theorem Plan.integerRun_weights {request : Request} (plan : Plan request) :
    plan.integerRun.weights = plan.integerWeights :=
  plan.grid.integerRun_weights plan.kernel (requestStiffness request) plan.stiffnessEncoding
    plan.source plan.source_nonnegative plan.source_bounded plan.tail.degree

def Plan.integerLower {request : Request} (plan : Plan request) : Vector plan.kernel :=
  fun i => plan.scale * plan.integerRun.centerValue i

theorem Plan.integerLower_eq {request : Request} (plan : Plan request) : plan.integerLower = plan.lower := by
  change (fun i => plan.scale * plan.integerRun.centerValue i) = _
  rw [plan.integerRun_eq.2.2]
  rfl

def Plan.integerUpper {request : Request} (plan : Plan request) : ℚ :=
  (∑ i, |request.candidate.rational i - plan.integerLower i|) + plan.arithmeticRadius + plan.tailRadius

theorem Plan.integerUpper_eq {request : Request} (plan : Plan request) : plan.integerUpper = plan.upper := by
  rw [Plan.integerUpper, plan.integerLower_eq]
  rfl

theorem Plan.integer_error_upper {request : Request} (plan : Plan request) : request.error ≤ (plan.integerUpper : ℝ) := by
  rw [plan.integerUpper_eq]
  exact plan.error_upper

theorem Plan.integer_accepts {request : Request} (plan : Plan request) (policy : Policy)
    (within : plan.integerUpper ≤ policy.threshold request.source) : request.Acceptable policy := by
  rw [plan.integerUpper_eq] at within
  exact plan.accepts policy within

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Plan.source_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source_bounded

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerRun

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerRun_eq

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerRun_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerRun_weights

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerLower

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerLower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerLower_eq

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerUpper

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerUpper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerUpper_eq

/-- info: 'Navier.Endpoint.Uniformization.Plan.integer_error_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integer_error_upper

/-- info: 'Navier.Endpoint.Uniformization.Plan.integer_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integer_accepts
