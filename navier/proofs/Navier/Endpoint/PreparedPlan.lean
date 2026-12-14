import Navier.Endpoint.WordPreparation

/-! Prepared integer operands retain the request, normalization and selected recurrence. -/

namespace Navier.Endpoint.Uniformization

def Kernel.wordMix (kernel : Kernel) (grid : Grid) : GridMix grid where
  first := (kernel.rightEncoding.units grid).val
  second := (kernel.leftEncoding.units grid).val
  bounded := by
    rw [UnitEncoding.units_val, UnitEncoding.units_val]
    exact (kernel.mix grid).bounded

theorem Kernel.wordMix_eq (kernel : Kernel) (grid : Grid) : kernel.wordMix grid = kernel.mix grid := by
  unfold wordMix mix
  congr 1
  · exact kernel.rightEncoding.units_val grid
  · exact kernel.leftEncoding.units_val grid

structure PreparedPlan {request : Request} (plan : Plan request) where
  stiffness : StiffnessEncoding (requestStiffness request)
  stiffness_eq : stiffness = plan.wordStiffness
  mix : GridMix plan.grid
  mix_eq : mix = plan.kernel.mix plan.grid
  source : GridVector plan.grid request.ring.cells
  source_eq : source = fun i => GridValue.round plan.grid (plan.source i)
    (plan.source_nonnegative i) (plan.source_bounded i)

def Plan.prepare {request : Request} (plan : Plan request) (scale : ScaleEncoding plan.scale) : PreparedPlan plan where
  stiffness := plan.wordStiffness
  stiffness_eq := rfl
  mix := plan.kernel.wordMix plan.grid
  mix_eq := plan.kernel.wordMix_eq plan.grid
  source := fun i => (plan.sourceEncoding scale i).units plan.grid
  source_eq := funext fun i => (plan.sourceEncoding scale i).units_eq plan.grid
    (plan.source_nonnegative i) (plan.source_bounded i)

def PreparedPlan.advance {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) {k : Nat}
    (state : IntegerState plan.grid plan.kernel (requestStiffness request) k) :
    IntegerState plan.grid plan.kernel (requestStiffness request) (k + 1) :=
  let weights := state.weights.nextInteger prepared.stiffness
  let propagated := prepared.mix.stencil state.propagated
  ⟨weights, propagated, fun i => weights.mix.apply (state.center i) (propagated i)⟩

theorem PreparedPlan.advance_eq {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) {k : Nat}
    (state : IntegerState plan.grid plan.kernel (requestStiffness request) k) :
    prepared.advance state = state.next prepared.stiffness := by
  unfold advance
  rw [prepared.mix_eq]
  rfl

def PreparedPlan.run {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) :
    (k : Nat) → IntegerState plan.grid plan.kernel (requestStiffness request) k
  | 0 => ⟨WeightBounds.initial plan.grid (requestStiffness request), prepared.source, prepared.source⟩
  | k + 1 => prepared.advance (prepared.run k)

theorem PreparedPlan.run_eq_integer {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) (k : Nat) :
    prepared.run k = plan.grid.integerRun plan.kernel (requestStiffness request) prepared.stiffness
      plan.source plan.source_nonnegative plan.source_bounded k := by
  induction k with
  | zero =>
    unfold run Grid.integerRun IntegerState.initial
    rw [prepared.source_eq]
  | succ k previous =>
    rw [run, prepared.advance_eq, previous]
    rfl

theorem PreparedPlan.run_eq {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) (k : Nat) :
    (prepared.run k).weights = (plan.grid.run plan.kernel (requestStiffness request) plan.source plan.source_nonnegative k).weights ∧
    (prepared.run k).propagatedValue =
      (plan.grid.run plan.kernel (requestStiffness request) plan.source plan.source_nonnegative k).vectors.propagated ∧
    (prepared.run k).centerValue =
      (plan.grid.run plan.kernel (requestStiffness request) plan.source plan.source_nonnegative k).vectors.center := by
  rw [prepared.run_eq_integer]
  exact plan.grid.integerRun_eq plan.kernel (requestStiffness request) prepared.stiffness
    plan.source plan.source_nonnegative plan.source_bounded k

theorem PreparedPlan.run_weights {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) (k : Nat) :
    (prepared.run k).weights = plan.grid.integerWeights (requestStiffness request) prepared.stiffness k := by
  rw [prepared.run_eq_integer]
  exact plan.grid.integerRun_weights plan.kernel (requestStiffness request) prepared.stiffness
    plan.source plan.source_nonnegative plan.source_bounded k

def PreparedPlan.scalarCapacity {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) :
    ScalarCapacity plan prepared.stiffness where
  inputBits := 4197
  degreeBits := plan.tail.degree.size
  encoding := by rw [prepared.stiffness_eq]; exact plan.wordStiffness_capacity
  degree := Nat.lt_size_self _

theorem PreparedPlan.step_fits {request : Request} {plan : Plan request} (prepared : PreparedPlan plan)
    (step : Fin plan.tail.degree) : ScalarStepCapacity prepared.scalarCapacity step :=
  prepared.scalarCapacity.step_fits step

def PreparedPlan.lower {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) : Vector plan.kernel :=
  fun i => plan.scale * (prepared.run plan.tail.degree).centerValue i

theorem PreparedPlan.lower_eq {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) :
    prepared.lower = plan.lower := by
  unfold lower
  rw [(prepared.run_eq plan.tail.degree).2.2]
  rfl

def PreparedPlan.upper {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) : ℚ :=
  (∑ i, |request.candidate.rational i - prepared.lower i|) + plan.arithmeticRadius + plan.tailRadius

theorem PreparedPlan.upper_eq {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) :
    prepared.upper = plan.upper := by
  rw [upper, prepared.lower_eq]
  rfl

noncomputable section

theorem PreparedPlan.error_upper {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) :
    request.error ≤ (prepared.upper : ℝ) := by
  rw [prepared.upper_eq]
  exact plan.error_upper

theorem PreparedPlan.accepts {request : Request} {plan : Plan request} (prepared : PreparedPlan plan) (policy : Policy)
    (within : prepared.upper ≤ policy.threshold request.source) : request.Acceptable policy := by
  rw [prepared.upper_eq] at within
  exact plan.accepts policy within

end
end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Kernel.wordMix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.wordMix

/-- info: 'Navier.Endpoint.Uniformization.Kernel.wordMix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.wordMix_eq

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan

/-- info: 'Navier.Endpoint.Uniformization.Plan.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.prepare

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.advance

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.advance_eq

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.run

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.run_eq_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.run_eq_integer

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.run_eq

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.run_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.run_weights

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.scalarCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.scalarCapacity

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.step_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.step_fits

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.lower

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.lower_eq

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.upper

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.upper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.upper_eq

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.error_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.error_upper

/-- info: 'Navier.Endpoint.Uniformization.PreparedPlan.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparedPlan.accepts
