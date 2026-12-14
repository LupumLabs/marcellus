import Navier.Endpoint.Precision

/-! Missing-mass bounds for the executed rational recurrence. No conservation
property is attributed to rounded vectors or rounded coefficients. -/

namespace Navier.Endpoint.Uniformization

theorem Grid.mass_loss (grid : Grid) {n : Nat} (q : Fin n → ℚ) :
    (∑ i, q i) - n / grid.scale ≤ ∑ i, grid.down (q i) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => grid.down_loss (q i))
  simpa [Finset.sum_sub_distrib, div_eq_mul_inv] using bound

theorem Grid.coefficient_loss (grid : Grid) (kernel : Kernel) :
    1 - (grid.down kernel.right + grid.down kernel.left) ≤ 1 / grid.scale := by
  have right := Nat.lt_floor_add_one (kernel.right * grid.scale)
  have left := Nat.lt_floor_add_one (kernel.left * grid.scale)
  have exactSum : kernel.right * grid.scale + kernel.left * grid.scale = grid.scale := by
    rw [← add_mul, kernel.coefficients, one_mul]
  have integer : grid.size < ⌊kernel.right * grid.scale⌋₊ + ⌊kernel.left * grid.scale⌋₊ + 2 := by
    have bound : (grid.size : ℚ) < (⌊kernel.right * grid.scale⌋₊ : ℚ) +
        (⌊kernel.left * grid.scale⌋₊ : ℚ) + 2 := by change grid.scale < _; linarith
    exact_mod_cast bound
  have bound : (grid.size : ℚ) ≤ (⌊kernel.right * grid.scale⌋₊ : ℚ) +
      (⌊kernel.left * grid.scale⌋₊ : ℚ) + 1 := by exact_mod_cast (show grid.size ≤
        ⌊kernel.right * grid.scale⌋₊ + ⌊kernel.left * grid.scale⌋₊ + 1 by omega)
  change grid.scale ≤ _ at bound
  unfold Grid.down
  calc
    1 - ((⌊kernel.right * grid.scale⌋₊ : ℚ) / grid.scale +
        (⌊kernel.left * grid.scale⌋₊ : ℚ) / grid.scale) =
        (grid.scale - ((⌊kernel.right * grid.scale⌋₊ : ℚ) +
          (⌊kernel.left * grid.scale⌋₊ : ℚ))) / grid.scale := by
      rw [sub_div, add_div, div_self (ne_of_gt grid.scale_positive)]
    _ ≤ 1 / grid.scale := (div_le_div_iff_of_pos_right grid.scale_positive).mpr (by linarith)

theorem Grid.step_loss (grid : Grid) (kernel : Kernel) (q : Vector kernel)
    (normalized : ∑ i, q i ≤ 1) :
    (∑ i, q i) - (∑ i, grid.step kernel q i) ≤ (kernel.val.cells + 1 : ℚ) / grid.scale := by
  have rounded := grid.mass_loss (fun i => grid.down kernel.right * q ((finRotate kernel.val.cells).symm i) +
    grid.down kernel.left * q (finRotate kernel.val.cells i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp, ← add_mul] at rounded
  have below : grid.down kernel.right + grid.down kernel.left ≤ 1 := by
    simpa [kernel.coefficients] using add_le_add (grid.down_le _ kernel.right_nonneg)
      (grid.down_le _ kernel.left_nonneg)
  have deficit := mul_le_mul_of_nonneg_left normalized (sub_nonneg.mpr below)
  have coefficient := grid.coefficient_loss kernel
  change _ ≤ ∑ i, grid.step kernel q i at rounded
  rw [add_div]
  nlinarith

def LowerState.propagatedLoss {kernel : Kernel} {theta : Stiffness} {source : Vector kernel} {k : Nat}
    (state : LowerState kernel theta source k) : ℚ := (∑ i, source i) - ∑ i, state.propagated i

def LowerState.centerLoss {kernel : Kernel} {theta : Stiffness} {source : Vector kernel} {k : Nat}
    (state : LowerState kernel theta source k) : ℚ := (∑ i, source i) - ∑ i, state.center i

theorem LowerState.propagated_mass {kernel : Kernel} {theta : Stiffness} {source : Vector kernel} {k : Nat}
    (state : LowerState kernel theta source k) : (∑ i, state.propagated i) ≤ ∑ i, source i := by
  simpa [kernel.iterate_mass] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => state.propagated_below i)

theorem LowerState.center_mass {kernel : Kernel} {theta : Stiffness} {source : Vector kernel} {k : Nat}
    (state : LowerState kernel theta source k) : (∑ i, state.center i) ≤ ∑ i, source i := by
  simpa [kernel.center_mass] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => state.center_below i)

theorem LowerState.next_propagated_loss {kernel : Kernel} {theta : Stiffness}
    {source : Vector kernel} {k : Nat} (state : LowerState kernel theta source k)
    (grid : Grid) (weights : WeightBounds grid theta (k + 1)) (normalized : ∑ i, source i ≤ 1) :
    (state.next grid weights).propagatedLoss ≤ state.propagatedLoss +
      (kernel.val.cells + 1 : ℚ) / grid.scale := by
  have bound := grid.step_loss kernel state.propagated
    (le_trans state.propagated_mass normalized)
  dsimp [LowerState.propagatedLoss, LowerState.next]
  linarith

theorem LowerState.next_center_loss {kernel : Kernel} {theta : Stiffness}
    {source : Vector kernel} {k : Nat} (state : LowerState kernel theta source k)
    (grid : Grid) (weights : WeightBounds grid theta (k + 1)) :
    (state.next grid weights).centerLoss ≤
      (1 - weights.upperValue) * state.centerLoss +
      weights.lowerValue * (state.next grid weights).propagatedLoss +
      (∑ i, source i) * (weights.diameter : ℚ) / grid.scale + kernel.val.cells / grid.scale := by
  have rounded := grid.mass_loss (fun i => (1 - weights.upperValue) * state.center i +
    weights.lowerValue * grid.step kernel state.propagated i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at rounded
  rw [weights.diameter_value, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt grid.scale_positive)]
  dsimp [LowerState.centerLoss, LowerState.propagatedLoss, LowerState.next]
  linarith

theorem LowerState.next_loss_bound {kernel : Kernel} {theta : Stiffness}
    {source : Vector kernel} {k : Nat} (state : LowerState kernel theta source k)
    (grid : Grid) (weights : WeightBounds grid theta (k + 1)) (normalized : ∑ i, source i ≤ 1)
    {bound : ℚ} (propagated : state.propagatedLoss ≤ bound) (center : state.centerLoss ≤ bound) :
    (state.next grid weights).propagatedLoss ≤ bound + (2 * kernel.val.cells + 1 + weights.diameter : ℚ) / grid.scale ∧
    (state.next grid weights).centerLoss ≤ bound + (2 * kernel.val.cells + 1 + weights.diameter : ℚ) / grid.scale := by
  have boundNonnegative : 0 ≤ bound := le_trans (sub_nonneg.mpr state.center_mass) center
  have upperBound : weights.upperValue ≤ 1 := by
    apply (div_le_one grid.scale_positive).mpr
    change (weights.upper : ℚ) ≤ (grid.size : ℚ)
    exact_mod_cast weights.bounded
  have ordered : weights.lowerValue ≤ weights.upperValue := le_trans weights.below weights.above
  have nextPropagated := le_trans (state.next_propagated_loss grid weights normalized)
    (add_le_add propagated le_rfl)
  have centerBound := mul_le_mul_of_nonneg_left center (sub_nonneg.mpr upperBound)
  have propagatedBound := mul_le_mul_of_nonneg_left nextPropagated weights.nonnegative
  have massBound := div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (Nat.cast_nonneg weights.diameter) normalized) grid.scale_positive.le
  have combined := state.next_center_loss grid weights
  have coefficient : weights.lowerValue ≤ 1 := le_trans ordered upperBound
  have weightedIncrement := mul_le_of_le_one_left
    (div_nonneg (by positivity : (0 : ℚ) ≤ kernel.val.cells + 1) grid.scale_positive.le) coefficient
  have weightedBound := mul_le_mul_of_nonneg_right ordered boundNonnegative
  constructor
  · apply le_trans nextPropagated
    apply add_le_add le_rfl
    apply (div_le_div_iff_of_pos_right grid.scale_positive).mpr
    nlinarith [(Nat.cast_nonneg kernel.val.cells : (0 : ℚ) ≤ kernel.val.cells),
      (Nat.cast_nonneg weights.diameter : (0 : ℚ) ≤ weights.diameter)]
  · simp only [add_div, mul_div_assoc]
    simp only [add_div, mul_div_assoc] at nextPropagated combined propagatedBound weightedIncrement massBound
    nlinarith

def widthSum (cap k : Nat) : Nat := ∑ n ∈ Finset.range k, min (n + 1) cap

theorem widthSum_closed (cap k : Nat) :
    widthSum cap k = (min k cap) * (min k cap + 1) / 2 + cap * (k - min k cap) := by
  have doubled : ∀ n, 2 * widthSum cap n =
      (min n cap) * (min n cap + 1) + 2 * cap * (n - min n cap) := by
    intro n
    induction n with
    | zero => simp [widthSum]
    | succ n ih =>
      rw [widthSum, Finset.sum_range_succ]
      change 2 * (widthSum cap n + min (n + 1) cap) = _
      by_cases before : n + 1 ≤ cap
      · rw [min_eq_left before, min_eq_left (by omega : n ≤ cap)] at *
        simp only [Nat.sub_self, mul_zero, add_zero] at *
        nlinarith
      · have after : cap ≤ n := by omega
        rw [min_eq_right after] at ih
        rw [min_eq_right (by omega : cap ≤ n + 1)]
        have shift : n + 1 - cap = n - cap + 1 := by omega
        rw [shift]
        nlinarith
  have equality := doubled k
  rw [mul_assoc] at equality
  omega

def radiusCoefficient (cells : Nat) (theta : Stiffness) (k : Nat) : Nat :=
  cells + (2 * cells + 1) * k + widthSum (3 * widthScale theta) k

theorem radiusCoefficient_monotone (cells : Nat) (theta : Stiffness) : Monotone (radiusCoefficient cells theta) := by
  intro first last ordered
  have sums : widthSum (3 * widthScale theta) first ≤ widthSum (3 * widthScale theta) last := by
    exact Finset.sum_le_sum_of_subset (Finset.range_mono ordered)
  have linear := Nat.mul_le_mul_left (2 * cells + 1) ordered
  dsimp [radiusCoefficient]
  omega

theorem radiusCoefficient_zero (cells : Nat) (theta : Stiffness) :
    radiusCoefficient cells theta 0 = cells := by simp [radiusCoefficient, widthSum]

theorem radiusCoefficient_succ (cells : Nat) (theta : Stiffness) (k : Nat) :
    radiusCoefficient cells theta (k + 1) = radiusCoefficient cells theta k +
      (2 * cells + 1 + min (k + 1) (3 * widthScale theta)) := by
  simp only [radiusCoefficient, widthSum, Finset.sum_range_succ]
  ring

theorem radiusCoefficient_closed (cells : Nat) (theta : Stiffness) (k : Nat) :
    let s := widthScale theta
    let j := min k (3 * s)
    radiusCoefficient cells theta k = cells + (2 * cells + 1) * k +
      j * (j + 1) / 2 + 3 * s * (k - j) := by
  dsimp only
  rw [radiusCoefficient, widthSum_closed]
  omega

theorem Grid.run_weights (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ source i) (k : Nat) :
    (grid.run kernel theta source nonnegative k).weights = grid.weights theta k := by
  induction k with
  | zero => rfl
  | succ k ih => change (grid.run kernel theta source nonnegative k).weights.next = _; rw [ih]; rfl

theorem Grid.run_loss (grid : Grid) (kernel : Kernel) (theta : Stiffness) (source : Vector kernel)
    (nonnegative : ∀ i, 0 ≤ source i) (normalized : ∑ i, source i ≤ 1)
    (resolved : theta.val ≤ grid.scale) (k : Nat) :
    let state := (grid.run kernel theta source nonnegative k).vectors
    state.propagatedLoss ≤ (radiusCoefficient kernel.val.cells theta k : ℚ) / grid.scale ∧
    state.centerLoss ≤ (radiusCoefficient kernel.val.cells theta k : ℚ) / grid.scale := by
  dsimp only
  induction k with
  | zero =>
    rw [radiusCoefficient_zero]
    have bound := grid.mass_loss source
    constructor <;> dsimp [Grid.run, LowerState.initial, LowerState.propagatedLoss, LowerState.centerLoss] <;> linarith
  | succ k ih =>
    let previous := grid.run kernel theta source nonnegative k
    have losses := previous.vectors.next_loss_bound grid previous.weights.next normalized ih.1 ih.2
    have width : previous.weights.next.diameter ≤ min (k + 1) (3 * widthScale theta) := by
      change (grid.run kernel theta source nonnegative k).weights.next.diameter ≤ _
      rw [grid.run_weights]
      exact grid.weights_envelope theta resolved (k + 1)
    have increment : (2 * kernel.val.cells + 1 + previous.weights.next.diameter : ℚ) / grid.scale ≤
        (2 * kernel.val.cells + 1 + min (k + 1) (3 * widthScale theta) : ℚ) / grid.scale := by
      apply (div_le_div_iff_of_pos_right grid.scale_positive).mpr
      exact add_le_add le_rfl (by exact_mod_cast width)
    rw [radiusCoefficient_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
    simpa only [Grid.run, previous, add_div, Nat.cast_one] using
      And.intro (le_trans losses.1 (add_le_add le_rfl increment))
        (le_trans losses.2 (add_le_add le_rfl increment))

theorem radiusCoefficient_le_integer (cells : Nat) (theta : Stiffness) (k : Nat) :
    radiusCoefficient cells theta k ≤ cells + (2 * cells + 1) * k + k * (k + 1) / 2 := by
  have sums : widthSum (3 * widthScale theta) k ≤ widthSum k k := by
    apply Finset.sum_le_sum
    intro n inside
    have index : n + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp inside)
    rw [min_eq_left index]
    exact min_le_left _ _
  rw [widthSum_closed k k] at sums
  simpa [radiusCoefficient] using Nat.add_le_add_left sums (cells + (2 * cells + 1) * k)

theorem Grid.run_center_distance (grid : Grid) (kernel : Kernel) (theta : Stiffness)
    (source : Vector kernel) (nonnegative : ∀ i, 0 ≤ source i) (normalized : ∑ i, source i ≤ 1)
    (resolved : theta.val ≤ grid.scale) (k : Nat) :
    (∑ i, |kernel.center theta source k i - (grid.run kernel theta source nonnegative k).vectors.center i|) ≤
      (radiusCoefficient kernel.val.cells theta k : ℚ) / grid.scale := by
  have losses := (grid.run_loss kernel theta source nonnegative normalized resolved k).2
  simp only [abs_of_nonneg (sub_nonneg.mpr
    ((grid.run kernel theta source nonnegative k).vectors.center_below _)),
    Finset.sum_sub_distrib, kernel.center_mass]
  exact losses

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.Grid.mass_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.mass_loss

/-- info: 'Navier.Endpoint.Uniformization.Grid.coefficient_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.coefficient_loss

/-- info: 'Navier.Endpoint.Uniformization.Grid.step_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.step_loss

/-- info: 'Navier.Endpoint.Uniformization.LowerState.propagated_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.propagated_mass

/-- info: 'Navier.Endpoint.Uniformization.LowerState.center_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.center_mass

/-- info: 'Navier.Endpoint.Uniformization.LowerState.next_propagated_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.next_propagated_loss

/-- info: 'Navier.Endpoint.Uniformization.LowerState.next_center_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.next_center_loss

/-- info: 'Navier.Endpoint.Uniformization.LowerState.next_loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.next_loss_bound

/-- info: 'Navier.Endpoint.Uniformization.widthSum_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.widthSum_closed

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient_zero

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient_succ

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient_closed

/-- info: 'Navier.Endpoint.Uniformization.Grid.run_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.run_weights

/-- info: 'Navier.Endpoint.Uniformization.Grid.run_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.run_loss

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient_le_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient_le_integer

/-- info: 'Navier.Endpoint.Uniformization.Grid.run_center_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.run_center_distance

/-- info: 'Navier.Endpoint.Uniformization.LowerState.propagatedLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.propagatedLoss

/-- info: 'Navier.Endpoint.Uniformization.LowerState.centerLoss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.LowerState.centerLoss

/-- info: 'Navier.Endpoint.Uniformization.widthSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.widthSum

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient

/-- info: 'Navier.Endpoint.Uniformization.radiusCoefficient_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.radiusCoefficient_monotone
