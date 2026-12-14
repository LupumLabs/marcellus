import Navier.Endpoint.Plan
import Navier.Endpoint.IntegerCapacity
import Mathlib.Data.Nat.Size

/-! Scalar widths and integer recurrence retain the plan's actual request. -/

namespace Navier.Endpoint.Uniformization

def Plan.stiffnessEncoding {request : Request} (_plan : Plan request) : StiffnessEncoding (requestStiffness request) :=
  StiffnessEncoding.canonical (requestStiffness request)

def Plan.integerWeights {request : Request} (plan : Plan request) :
    WeightBounds plan.grid (requestStiffness request) plan.tail.degree :=
  plan.grid.integerWeights (requestStiffness request) plan.stiffnessEncoding plan.tail.degree

theorem Plan.integerWeights_eq {request : Request} (plan : Plan request) : plan.integerWeights = plan.run.weights := by
  rw [Plan.integerWeights, Grid.integerWeights_eq, Plan.run, Grid.run_weights]

structure ScalarCapacity {request : Request} (plan : Plan request)
    (representation : StiffnessEncoding (requestStiffness request)) where
  inputBits : Nat
  degreeBits : Nat
  encoding : EncodingCapacity representation inputBits
  degree : plan.tail.degree < 2 ^ degreeBits

def ScalarCapacity.canonical {request : Request} (plan : Plan request)
    (representation : StiffnessEncoding (requestStiffness request)) : ScalarCapacity plan representation where
  inputBits := max representation.numerator.size representation.denominator.val.size
  degreeBits := plan.tail.degree.size
  encoding := ⟨(Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)),
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))⟩
  degree := Nat.lt_size_self _

theorem ScalarCapacity.next_degree_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)} (capacity : ScalarCapacity plan representation)
    (k : Nat) (before : k < plan.tail.degree) : k + 1 < 2 ^ capacity.degreeBits :=
  (Nat.succ_le_of_lt before).trans_lt capacity.degree

theorem ScalarCapacity.degreeProduct_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)} (capacity : ScalarCapacity plan representation)
    (n : Nat) (within : n ≤ plan.tail.degree) :
    n * representation.denominator.val < 2 ^ (capacity.degreeBits + capacity.inputBits) :=
  StiffnessEncoding.degreeProduct_fits capacity.encoding n (within.trans_lt capacity.degree)

theorem ScalarCapacity.numerator_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)} (capacity : ScalarCapacity plan representation)
    (value : Nat) (bounded : value ≤ plan.grid.size) :
    representation.scalarNumerator plan.grid value <
      2 ^ (capacity.inputBits + plan.grid.precision + plan.grid.precision) :=
  StiffnessEncoding.scalarNumerator_fits capacity.encoding plan.grid value bounded

theorem ScalarCapacity.divisor_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)} (capacity : ScalarCapacity plan representation)
    (k value : Nat) (before : k < plan.tail.degree) (bounded : value ≤ plan.grid.size) :
    (representation.scalarDivisor plan.grid k value).val <
      2 ^ (capacity.degreeBits + capacity.inputBits + plan.grid.precision + 1) :=
  StiffnessEncoding.scalarDivisor_fits capacity.encoding plan.grid k value
    ((Nat.succ_le_of_lt before).trans_lt capacity.degree) bounded

theorem ScalarCapacity.clamp_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)} (capacity : ScalarCapacity plan representation) (n : Nat) :
    (representation.numerator - n * representation.denominator.val) * plan.grid.size <
      2 ^ (capacity.inputBits + plan.grid.precision) :=
  StiffnessEncoding.clampNumerator_fits capacity.encoding plan.grid n

structure ScalarStepCapacity {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)}
    (capacity : ScalarCapacity plan representation) (step : Fin plan.tail.degree) : Prop where
  lower : ScalarOperandsFit representation plan.grid step.val
    (plan.grid.integerWeights (requestStiffness request) representation step.val).lower
    capacity.inputBits capacity.degreeBits
  upper : ScalarOperandsFit representation plan.grid step.val
    (plan.grid.integerWeights (requestStiffness request) representation step.val).upper
    capacity.inputBits capacity.degreeBits
  clampNumerator :
    (representation.numerator - (step.val + 1) * representation.denominator.val) * plan.grid.size <
      2 ^ (capacity.inputBits + plan.grid.precision)
  clamp : representation.clamp plan.grid (step.val + 1) < 2 ^ (plan.grid.precision + 1)
  endpoints :
    (plan.grid.integerWeights (requestStiffness request) representation (step.val + 1)).lower <
      2 ^ (plan.grid.precision + 1) ∧
    (plan.grid.integerWeights (requestStiffness request) representation (step.val + 1)).upper <
      2 ^ (plan.grid.precision + 1)

theorem ScalarCapacity.step_fits {request : Request} {plan : Plan request}
    {representation : StiffnessEncoding (requestStiffness request)}
    (capacity : ScalarCapacity plan representation) (step : Fin plan.tail.degree) : ScalarStepCapacity capacity step := by
  let bounds := plan.grid.integerWeights (requestStiffness request) representation step.val
  have degree := capacity.next_degree_fits step.val step.isLt
  exact {
    lower := capacity.encoding.operands_fit plan.grid step.val bounds.lower degree (bounds.ordered.trans bounds.bounded)
    upper := capacity.encoding.operands_fit plan.grid step.val bounds.upper degree bounds.bounded
    clampNumerator := capacity.clamp_fits (step.val + 1)
    clamp := (representation.clamp_bounded plan.grid (step.val + 1)).trans_lt plan.grid.size_fits
    endpoints := (plan.grid.integerWeights (requestStiffness request) representation (step.val + 1)).endpoints_fit }

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Plan.stiffnessEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.stiffnessEncoding

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerWeights

/-- info: 'Navier.Endpoint.Uniformization.Plan.integerWeights_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.integerWeights_eq

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.canonical

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.next_degree_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.next_degree_fits

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.degreeProduct_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.degreeProduct_fits

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.numerator_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.numerator_fits

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.divisor_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.divisor_fits

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.clamp_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.clamp_fits

/-- info: 'Navier.Endpoint.Uniformization.ScalarStepCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarStepCapacity

/-- info: 'Navier.Endpoint.Uniformization.ScalarCapacity.step_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarCapacity.step_fits
