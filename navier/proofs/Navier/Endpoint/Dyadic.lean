import Navier.Endpoint.Uniformization
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact, unbounded grid arithmetic. Capacity, work admission and native
division correspondence are separate obligations. -/

namespace Navier.Endpoint.Uniformization

structure Grid where
  precision : Nat

def Grid.size (grid : Grid) : Nat := 2 ^ grid.precision

def Grid.scale (grid : Grid) : ℚ := grid.size

theorem Grid.scale_positive (grid : Grid) : 0 < grid.scale := by
  unfold Grid.scale Grid.size
  positivity

def Grid.down (grid : Grid) (value : ℚ) : ℚ := (⌊value * grid.scale⌋₊ : ℚ) / grid.scale

theorem Grid.down_nonneg (grid : Grid) (value : ℚ) : 0 ≤ grid.down value :=
  div_nonneg (Nat.cast_nonneg _) grid.scale_positive.le

theorem Grid.down_le (grid : Grid) (value : ℚ) (nonnegative : 0 ≤ value) :
    grid.down value ≤ value := by
  apply (div_le_iff₀ grid.scale_positive).mpr
  exact Nat.floor_le (mul_nonneg nonnegative grid.scale_positive.le)

theorem Grid.down_loss (grid : Grid) (value : ℚ) :
    value - 1 / grid.scale ≤ grid.down value := by
  apply (le_div_iff₀ grid.scale_positive).mpr
  have floor := (Nat.lt_floor_add_one (value * grid.scale)).le
  have nonzero := ne_of_gt grid.scale_positive
  field_simp
  nlinarith

def weightUpdate (theta : Stiffness) (k : Nat) (value : ℚ) : ℚ :=
  theta.val * value / ((k + 1) + theta.val * value)

theorem weightUpdate_nonneg (theta : Stiffness) (k : Nat) {value : ℚ}
    (nonnegative : 0 ≤ value) : 0 ≤ weightUpdate theta k value := by
  unfold weightUpdate
  exact div_nonneg (mul_nonneg theta.property nonnegative)
    (add_nonneg (by positivity) (mul_nonneg theta.property nonnegative))

theorem weightUpdate_monotone (theta : Stiffness) (k : Nat) {lo hi : ℚ}
    (nonnegative : 0 ≤ lo) (ordered : lo ≤ hi) :
    weightUpdate theta k lo ≤ weightUpdate theta k hi := by
  have degree : (0 : ℚ) < k + 1 := by positivity
  have loProduct := mul_nonneg theta.property nonnegative
  have hiProduct := mul_nonneg theta.property (le_trans nonnegative ordered)
  unfold weightUpdate
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg degree loProduct)
    (add_pos_of_pos_of_nonneg degree hiProduct)).mpr
  nlinarith [mul_le_mul_of_nonneg_left ordered theta.property]

theorem lastWeight_clamp (theta : Stiffness) (positive : 0 < theta.val) (k : Nat) :
    1 - (k : ℚ) / theta.val ≤ lastWeight theta k := by
  induction k with
  | zero => simp [lastWeight_zero]
  | succ k ih =>
    by_cases before : (k + 1 : ℚ) < theta.val
    · have previous : theta.val - k ≤ theta.val * lastWeight theta k := by
        have bound := mul_le_mul_of_nonneg_left ih positive.le
        field_simp at bound
        nlinarith
      have degree : (0 : ℚ) < k + 1 := by positivity
      have denominator := add_pos_of_pos_of_nonneg degree
        (mul_nonneg theta.property (lastWeight_bounds theta k).1)
      rw [lastWeight_succ]
      push_cast
      apply (le_div_iff₀ denominator).mpr
      apply (mul_le_mul_iff_right₀ positive).mp
      field_simp
      nlinarith [mul_nonneg degree.le (show 0 ≤ theta.val * lastWeight theta k -
        (theta.val - k) by linarith)]
    · have nonpositive : 1 - ((k + 1 : Nat) : ℚ) / theta.val ≤ 0 := by
        have := (one_le_div positive).mpr (le_of_not_gt before)
        push_cast
        linarith
      exact le_trans nonpositive (lastWeight_bounds theta (k + 1)).1

def lowerClamp (theta : Stiffness) (k : Nat) : ℚ :=
  if (k : ℚ) < theta.val then 1 - (k : ℚ) / theta.val else 0

theorem lowerClamp_nonneg (theta : Stiffness) (k : Nat) : 0 ≤ lowerClamp theta k := by
  unfold lowerClamp
  split_ifs with before
  · have positive : 0 < theta.val := lt_of_le_of_lt (Nat.cast_nonneg _) before
    exact sub_nonneg.mpr ((div_le_one positive).mpr before.le)
  · rfl

theorem lowerClamp_below (theta : Stiffness) (k : Nat) :
    lowerClamp theta k ≤ lastWeight theta k := by
  unfold lowerClamp
  split_ifs with before
  · exact lastWeight_clamp theta (lt_of_le_of_lt (Nat.cast_nonneg _) before) k
  · exact (lastWeight_bounds theta k).1

/-- Endpoints count grid units and retain the clamp at their own degree. -/
structure WeightBounds (grid : Grid) (theta : Stiffness) (k : Nat) where
  lower : Nat
  upper : Nat
  below : (lower : ℚ) / grid.scale ≤ lastWeight theta k
  above : lastWeight theta k ≤ (upper : ℚ) / grid.scale
  bounded : upper ≤ grid.size
  clamped : grid.down (lowerClamp theta k) ≤ (lower : ℚ) / grid.scale

def WeightBounds.lowerValue {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : ℚ := bounds.lower / grid.scale

def WeightBounds.upperValue {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : ℚ := bounds.upper / grid.scale

theorem WeightBounds.ordered {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : bounds.lower ≤ bounds.upper := by
  exact_mod_cast (div_le_div_iff_of_pos_right grid.scale_positive).mp
    (le_trans bounds.below bounds.above)

theorem WeightBounds.nonnegative {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : 0 ≤ bounds.lowerValue :=
  div_nonneg (Nat.cast_nonneg _) grid.scale_positive.le

def WeightBounds.initial (grid : Grid) (theta : Stiffness) : WeightBounds grid theta 0 where
  lower := grid.size
  upper := grid.size
  below := by
    change grid.scale / grid.scale ≤ _
    simp [lastWeight_zero, ne_of_gt grid.scale_positive]
  above := by
    change _ ≤ grid.scale / grid.scale
    simp [lastWeight_zero, ne_of_gt grid.scale_positive]
  bounded := le_rfl
  clamped := by
    have bound := le_trans (grid.down_le _ (lowerClamp_nonneg theta 0)) (lowerClamp_below theta 0)
    change _ ≤ grid.scale / grid.scale
    simpa [lastWeight_zero, ne_of_gt grid.scale_positive] using bound

def WeightBounds.next {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : WeightBounds grid theta (k + 1) where
  lower := max ⌊weightUpdate theta k bounds.lowerValue * grid.scale⌋₊
    ⌊lowerClamp theta (k + 1) * grid.scale⌋₊
  upper := min grid.size ⌈weightUpdate theta k bounds.upperValue * grid.scale⌉₊
  below := by
    rw [Nat.cast_max, ← max_div_div_right grid.scale_positive.le]
    apply max_le
    · apply le_trans (grid.down_le _ (weightUpdate_nonneg theta k bounds.nonnegative))
      rw [lastWeight_succ]
      exact weightUpdate_monotone theta k bounds.nonnegative bounds.below
    · exact le_trans (grid.down_le _ (lowerClamp_nonneg theta (k + 1)))
        (lowerClamp_below theta (k + 1))
  above := by
    rw [Nat.cast_min, ← min_div_div_right grid.scale_positive.le]
    apply le_min
    · change _ ≤ grid.scale / grid.scale
      simpa [ne_of_gt grid.scale_positive] using (lastWeight_bounds theta (k + 1)).2
    · apply le_trans _ ((le_div_iff₀ grid.scale_positive).mpr (Nat.le_ceil _))
      rw [lastWeight_succ]
      exact weightUpdate_monotone theta k (lastWeight_bounds theta k).1 bounds.above
  bounded := min_le_left _ _
  clamped := by
    apply (div_le_div_iff_of_pos_right grid.scale_positive).mpr
    exact_mod_cast le_max_right ⌊weightUpdate theta k bounds.lowerValue * grid.scale⌋₊
      ⌊lowerClamp theta (k + 1) * grid.scale⌋₊

def Grid.weights (grid : Grid) (theta : Stiffness) : (k : Nat) → WeightBounds grid theta k
  | 0 => WeightBounds.initial grid theta
  | k + 1 => (grid.weights theta k).next

def Grid.step (grid : Grid) (kernel : Kernel) (q : Vector kernel) : Vector kernel := fun i =>
  grid.down (grid.down kernel.right * q ((finRotate kernel.val.cells).symm i) +
    grid.down kernel.left * q (finRotate kernel.val.cells i))

theorem Grid.step_below (grid : Grid) (kernel : Kernel) {lower upper : Vector kernel}
    (nonnegative : ∀ i, 0 ≤ lower i) (below : ∀ i, lower i ≤ upper i) :
    ∀ i, grid.step kernel lower i ≤ kernel.step upper i := by
  intro i
  apply le_trans (grid.down_le _ (add_nonneg
    (mul_nonneg (grid.down_nonneg _) (nonnegative _))
    (mul_nonneg (grid.down_nonneg _) (nonnegative _))))
  apply add_le_add
  · exact mul_le_mul (grid.down_le _ kernel.right_nonneg) (below _) (nonnegative _)
      kernel.right_nonneg
  · exact mul_le_mul (grid.down_le _ kernel.left_nonneg) (below _) (nonnegative _)
      kernel.left_nonneg

structure LowerState (kernel : Kernel) (theta : Stiffness) (source : Vector kernel) (k : Nat) where
  propagated : Vector kernel
  center : Vector kernel
  propagated_nonneg : ∀ i, 0 ≤ propagated i
  propagated_below : ∀ i, propagated i ≤ kernel.iterate source k i
  center_nonneg : ∀ i, 0 ≤ center i
  center_below : ∀ i, center i ≤ kernel.center theta source k i

def LowerState.initial (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ source i) : LowerState kernel theta source 0 where
  propagated := fun i => grid.down (source i)
  center := fun i => grid.down (source i)
  propagated_nonneg := fun i => grid.down_nonneg _
  propagated_below := fun i => grid.down_le _ (nonnegative i)
  center_nonneg := fun i => grid.down_nonneg _
  center_below := by rw [kernel.center_zero]; exact fun i => grid.down_le _ (nonnegative i)

def LowerState.next {kernel : Kernel} {theta : Stiffness} {source : Vector kernel} {k : Nat}
    (state : LowerState kernel theta source k) (grid : Grid) (bounds : WeightBounds grid theta (k + 1)) :
    LowerState kernel theta source (k + 1) where
  propagated := grid.step kernel state.propagated
  center := fun i => grid.down ((1 - bounds.upperValue) * state.center i +
    bounds.lowerValue * grid.step kernel state.propagated i)
  propagated_nonneg := fun i => grid.down_nonneg _
  propagated_below := grid.step_below kernel state.propagated_nonneg state.propagated_below
  center_nonneg := fun i => grid.down_nonneg _
  center_below := by
    intro i
    have newNonneg : 0 ≤ grid.step kernel state.propagated i := grid.down_nonneg _
    have newBelow := grid.step_below kernel state.propagated_nonneg state.propagated_below i
    have bounded : bounds.upperValue ≤ 1 := by
      apply (div_le_one grid.scale_positive).mpr
      change (bounds.upper : ℚ) ≤ (grid.size : ℚ)
      exact_mod_cast bounds.bounded
    have coefficient := sub_nonneg.mpr bounded
    apply le_trans (grid.down_le _ (add_nonneg (mul_nonneg coefficient (state.center_nonneg i))
      (mul_nonneg bounds.nonnegative newNonneg)))
    rw [kernel.center_succ]
    apply add_le_add
    · exact mul_le_mul (sub_le_sub_left bounds.above 1) (state.center_below i)
        (state.center_nonneg i) (sub_nonneg.mpr (lastWeight_bounds _ _).2)
    · exact mul_le_mul bounds.below newBelow newNonneg (lastWeight_bounds _ _).1

structure RoundedState (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel) (k : Nat) where
  weights : WeightBounds grid theta k
  vectors : LowerState kernel theta source k

def Grid.run (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ source i) : (k : Nat) → RoundedState grid kernel theta source k
  | 0 => ⟨WeightBounds.initial grid theta, LowerState.initial grid kernel theta source nonnegative⟩
  | k + 1 =>
    let previous := grid.run kernel theta source nonnegative k
    let weights := previous.weights.next
    ⟨weights, previous.vectors.next grid weights⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Grid.scale_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.scale_positive

/-- info: 'Navier.Endpoint.Uniformization.Grid.down_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.down_nonneg

/-- info: 'Navier.Endpoint.Uniformization.Grid.down_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.down_le

/-- info: 'Navier.Endpoint.Uniformization.Grid.down_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.down_loss

/-- info: 'Navier.Endpoint.Uniformization.weightUpdate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weightUpdate_nonneg

/-- info: 'Navier.Endpoint.Uniformization.weightUpdate_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.weightUpdate_monotone

/-- info: 'Navier.Endpoint.Uniformization.lastWeight_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lastWeight_clamp

/-- info: 'Navier.Endpoint.Uniformization.lowerClamp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lowerClamp_nonneg

/-- info: 'Navier.Endpoint.Uniformization.lowerClamp_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.lowerClamp_below

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.ordered

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Grid.step_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.step_below

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.initial

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.next

/-- info: 'Navier.Endpoint.Uniformization.Grid.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.weights

/-- info: 'Navier.Endpoint.Uniformization.LowerState.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.initial

/-- info: 'Navier.Endpoint.Uniformization.LowerState.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.next

/-- info: 'Navier.Endpoint.Uniformization.Grid.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.run
