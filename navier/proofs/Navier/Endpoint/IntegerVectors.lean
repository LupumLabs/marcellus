import Navier.Endpoint.GridArithmetic

/-! Integer vector updates preserve coefficient rounding and the lower-center asymmetry. -/

namespace Navier.Endpoint.Uniformization

def Kernel.mix (kernel : Kernel) (grid : Grid) : GridMix grid where
  first := ⌊kernel.right * grid.scale⌋₊
  second := ⌊kernel.left * grid.scale⌋₊
  bounded := by
    have first := Nat.floor_le (mul_nonneg kernel.right_nonneg grid.scale_positive.le)
    have second := Nat.floor_le (mul_nonneg kernel.left_nonneg grid.scale_positive.le)
    have bound : (⌊kernel.right * grid.scale⌋₊ : ℚ) + ⌊kernel.left * grid.scale⌋₊ ≤ (grid.size : ℚ) := by
      calc
        _ ≤ kernel.right * grid.scale + kernel.left * grid.scale := add_le_add first second
        _ = grid.scale := by rw [← add_mul, kernel.coefficients, one_mul]
    exact_mod_cast bound

theorem Kernel.stencil_value (kernel : Kernel) (grid : Grid) (values : GridVector grid kernel.val.cells) :
    (fun i => ((kernel.mix grid).stencil values i).value) = grid.step kernel (fun i => (values i).value) := by
  funext i
  exact (kernel.mix grid).apply_value _ _

def WeightBounds.mix {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : GridMix grid where
  first := grid.size - bounds.upper
  second := bounds.lower
  bounded := by have ordered := bounds.ordered; have bounded := bounds.bounded; omega

theorem WeightBounds.mix_apply_value {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (x y : GridValue grid) :
    (bounds.mix.apply x y).value = grid.down ((1 - bounds.upperValue) * x.value + bounds.lowerValue * y.value) := by
  rw [GridMix.apply_value]
  have first : ((grid.size - bounds.upper : Nat) : ℚ) / grid.scale = 1 - bounds.upperValue := by
    rw [Nat.cast_sub bounds.bounded, sub_div]
    change grid.scale / grid.scale - bounds.upperValue = _
    rw [div_self (ne_of_gt grid.scale_positive)]
  change grid.down (((grid.size - bounds.upper : Nat) : ℚ) / grid.scale * x.value + bounds.lowerValue * y.value) = _
  rw [first]

structure IntegerState (grid : Grid) (kernel : Kernel) (theta : Stiffness) (k : Nat) where
  weights : WeightBounds grid theta k
  propagated : GridVector grid kernel.val.cells
  center : GridVector grid kernel.val.cells

def IntegerState.propagatedValue {grid : Grid} {kernel : Kernel} {theta : Stiffness} {k : Nat}
    (state : IntegerState grid kernel theta k) : Vector kernel := fun i => (state.propagated i).value

def IntegerState.centerValue {grid : Grid} {kernel : Kernel} {theta : Stiffness} {k : Nat}
    (state : IntegerState grid kernel theta k) : Vector kernel := fun i => (state.center i).value

def IntegerState.initial (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ source i) (bounded : ∀ i, source i ≤ 1) : IntegerState grid kernel theta 0 where
  weights := WeightBounds.initial grid theta
  propagated := fun i => GridValue.round grid (source i) (nonnegative i) (bounded i)
  center := fun i => GridValue.round grid (source i) (nonnegative i) (bounded i)

def IntegerState.next {grid : Grid} {kernel : Kernel} {theta : Stiffness} {k : Nat}
    (state : IntegerState grid kernel theta k) (encoding : StiffnessEncoding theta) : IntegerState grid kernel theta (k + 1) :=
  let weights := state.weights.nextInteger encoding
  let propagated := (kernel.mix grid).stencil state.propagated
  ⟨weights, propagated, fun i => weights.mix.apply (state.center i) (propagated i)⟩

theorem IntegerState.next_propagated {grid : Grid} {kernel : Kernel} {theta : Stiffness} {k : Nat}
    (state : IntegerState grid kernel theta k) (encoding : StiffnessEncoding theta) :
    (state.next encoding).propagatedValue = grid.step kernel state.propagatedValue :=
  kernel.stencil_value grid state.propagated

theorem IntegerState.next_center {grid : Grid} {kernel : Kernel} {theta : Stiffness} {k : Nat}
    (state : IntegerState grid kernel theta k) (encoding : StiffnessEncoding theta) :
    (state.next encoding).centerValue = fun i =>
      grid.down ((1 - (state.weights.nextInteger encoding).upperValue) * state.centerValue i +
        (state.weights.nextInteger encoding).lowerValue * grid.step kernel state.propagatedValue i) := by
  funext i
  change ((state.weights.nextInteger encoding).mix.apply (state.center i)
    ((kernel.mix grid).stencil state.propagated i)).value = _
  rw [WeightBounds.mix_apply_value, congrFun (kernel.stencil_value grid state.propagated) i]
  rfl

def Grid.integerRun (grid : Grid) (kernel : Kernel) (theta : Stiffness) (encoding : StiffnessEncoding theta)
    (source : Vector kernel) (nonnegative : ∀ i, 0 ≤ source i) (bounded : ∀ i, source i ≤ 1) :
    (k : Nat) → IntegerState grid kernel theta k
  | 0 => IntegerState.initial grid kernel theta source nonnegative bounded
  | k + 1 => (grid.integerRun kernel theta encoding source nonnegative bounded k).next encoding

theorem Grid.integerRun_weights (grid : Grid) (kernel : Kernel) (theta : Stiffness) (encoding : StiffnessEncoding theta)
    (source : Vector kernel) (nonnegative : ∀ i, 0 ≤ source i) (bounded : ∀ i, source i ≤ 1) (k : Nat) :
    (grid.integerRun kernel theta encoding source nonnegative bounded k).weights = grid.integerWeights theta encoding k := by
  induction k with
  | zero => rfl
  | succ k previous =>
    change (grid.integerRun kernel theta encoding source nonnegative bounded k).weights.nextInteger encoding = _
    rw [previous]
    rfl

theorem Grid.integerRun_eq (grid : Grid) (kernel : Kernel) (theta : Stiffness) (encoding : StiffnessEncoding theta)
    (source : Vector kernel) (nonnegative : ∀ i, 0 ≤ source i) (bounded : ∀ i, source i ≤ 1) (k : Nat) :
    (grid.integerRun kernel theta encoding source nonnegative bounded k).weights = (grid.run kernel theta source nonnegative k).weights ∧
    (grid.integerRun kernel theta encoding source nonnegative bounded k).propagatedValue =
      (grid.run kernel theta source nonnegative k).vectors.propagated ∧
    (grid.integerRun kernel theta encoding source nonnegative bounded k).centerValue =
      (grid.run kernel theta source nonnegative k).vectors.center := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k previous =>
    refine ⟨?_, ?_, ?_⟩
    · change ((grid.integerRun kernel theta encoding source nonnegative bounded k).weights.nextInteger encoding) = _
      rw [previous.1, WeightBounds.nextInteger_eq]
      rfl
    · rw [integerRun, IntegerState.next_propagated, previous.2.1]
      rfl
    · rw [integerRun, IntegerState.next_center, previous.1, WeightBounds.nextInteger_eq, previous.2.1, previous.2.2]
      rfl

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Kernel.mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.mix

/-- info: 'Navier.Endpoint.Uniformization.Kernel.stencil_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Kernel.stencil_value

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.mix

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.mix_apply_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.mix_apply_value

/-- info: 'Navier.Endpoint.Uniformization.IntegerState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.propagatedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.propagatedValue

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.centerValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.centerValue

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.initial

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.next

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.next_propagated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.next_propagated

/-- info: 'Navier.Endpoint.Uniformization.IntegerState.next_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerState.next_center

/-- info: 'Navier.Endpoint.Uniformization.Grid.integerRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.integerRun

/-- info: 'Navier.Endpoint.Uniformization.Grid.integerRun_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.integerRun_weights

/-- info: 'Navier.Endpoint.Uniformization.Grid.integerRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.integerRun_eq
