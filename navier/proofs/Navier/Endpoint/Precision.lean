import Navier.Endpoint.Dyadic
import Mathlib.Data.Nat.Sqrt

/-! Scalar diameter bounds for the clamped recurrence. The resolution hypothesis
binds the stiffness to the same grid that produced the endpoints. -/

namespace Navier.Endpoint.Uniformization

def contraction (theta : Stiffness) (k : Nat) : ℚ :=
  if (k + 1 : ℚ) ≤ theta.val then (k + 1 : ℚ) / theta.val else theta.val / (k + 1)

theorem contraction_nonneg (theta : Stiffness) (k : Nat) : 0 ≤ contraction theta k := by
  unfold contraction
  split_ifs
  · exact div_nonneg (by positivity) theta.property
  · exact div_nonneg theta.property (by positivity)

theorem contraction_le_one (theta : Stiffness) (k : Nat) : contraction theta k ≤ 1 := by
  unfold contraction
  split_ifs with before
  · exact (div_le_one (lt_of_lt_of_le (by positivity) before)).mpr before
  · exact (div_le_one (by positivity)).mpr (le_of_not_ge before)

private theorem weightUpdate_gap (theta : Stiffness) (k : Nat) {lo hi bound : ℚ}
    (nonnegative : 0 ≤ lo) (ordered : lo ≤ hi) (positive : 0 < bound)
    (denominator : bound ≤ (k + 1) + theta.val * lo) :
    weightUpdate theta k hi - weightUpdate theta k lo ≤
      (theta.val * (k + 1) / (bound * bound)) * (hi - lo) := by
  have degree : (0 : ℚ) < k + 1 := by positivity
  have loPositive := add_pos_of_pos_of_nonneg degree (mul_nonneg theta.property nonnegative)
  have hiPositive := add_pos_of_pos_of_nonneg degree
    (mul_nonneg theta.property (le_trans nonnegative ordered))
  have hiBound : bound ≤ (k + 1) + theta.val * hi :=
    le_trans denominator (add_le_add_right (mul_le_mul_of_nonneg_left ordered theta.property) _)
  calc
    weightUpdate theta k hi - weightUpdate theta k lo =
        theta.val * (k + 1) * (hi - lo) /
          (((k + 1) + theta.val * lo) * ((k + 1) + theta.val * hi)) := by
      unfold weightUpdate
      field_simp
      ring
    _ ≤ theta.val * (k + 1) * (hi - lo) / (bound * bound) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg theta.property degree.le) (sub_nonneg.mpr ordered))
        (mul_pos positive positive)
        (mul_le_mul denominator hiBound positive.le loPositive.le)
    _ = _ := by ring

theorem WeightBounds.image_diameter {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (resolved : theta.val ≤ grid.scale) :
    weightUpdate theta k bounds.upperValue - weightUpdate theta k bounds.lowerValue ≤
      contraction theta k * (bounds.upperValue - bounds.lowerValue) := by
  have ordered : bounds.lowerValue ≤ bounds.upperValue := le_trans bounds.below bounds.above
  unfold contraction
  split_ifs with before
  · have positive : 0 < theta.val := lt_of_lt_of_le (by positivity) before
    have previous : (k : ℚ) < theta.val := by linarith
    have floor := le_trans (grid.down_loss (lowerClamp theta k)) bounds.clamped
    rw [lowerClamp, if_pos previous] at floor
    have scaled : theta.val - k - theta.val / grid.scale ≤ theta.val * bounds.lowerValue := by
      calc
        theta.val - k - theta.val / grid.scale =
            theta.val * (1 - (k : ℚ) / theta.val - 1 / grid.scale) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left floor positive.le
    have resolution := (div_le_one grid.scale_positive).mpr resolved
    have denominator : theta.val ≤ (k + 1) + theta.val * bounds.lowerValue := by linarith
    have gap := weightUpdate_gap theta k bounds.nonnegative ordered positive denominator
    have coefficient : theta.val * (k + 1) / (theta.val * theta.val) =
        (k + 1 : ℚ) / theta.val := by field_simp
    rwa [coefficient] at gap
  · have degree : (0 : ℚ) < k + 1 := by positivity
    have denominator : (k + 1 : ℚ) ≤ (k + 1) + theta.val * bounds.lowerValue :=
      le_add_of_nonneg_right (mul_nonneg theta.property bounds.nonnegative)
    have gap := weightUpdate_gap theta k bounds.nonnegative ordered degree denominator
    have coefficient : theta.val * (k + 1) / ((k + 1) * (k + 1)) =
        theta.val / (k + 1 : ℚ) := by field_simp
    rwa [coefficient] at gap

def WeightBounds.diameter {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) : Nat := bounds.upper - bounds.lower

theorem WeightBounds.diameter_value {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) :
    (bounds.diameter : ℚ) = (bounds.upperValue - bounds.lowerValue) * grid.scale := by
  rw [WeightBounds.diameter, Nat.cast_sub bounds.ordered]
  dsimp [WeightBounds.upperValue, WeightBounds.lowerValue]
  field_simp [ne_of_gt grid.scale_positive]

private theorem rounded_diameter {lo hi : ℚ} :
    ⌈hi⌉₊ ≤ ⌊lo⌋₊ + 1 + ⌈hi - lo⌉₊ := by
  apply Nat.ceil_le.mpr
  push_cast
  have floor := (Nat.lt_floor_add_one lo).le
  have ceil := Nat.le_ceil (hi - lo)
  linarith

theorem WeightBounds.next_diameter {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (resolved : theta.val ≤ grid.scale) :
    bounds.next.diameter ≤ 1 + ⌈contraction theta k * bounds.diameter⌉₊ := by
  have gap := mul_le_mul_of_nonneg_right (bounds.image_diameter resolved) grid.scale_positive.le
  rw [mul_assoc, ← bounds.diameter_value] at gap
  have ceiling := Nat.ceil_mono gap
  rw [sub_mul] at ceiling
  have rounding := rounded_diameter (lo := weightUpdate theta k bounds.lowerValue * grid.scale)
    (hi := weightUpdate theta k bounds.upperValue * grid.scale)
  have lower := le_max_left ⌊weightUpdate theta k bounds.lowerValue * grid.scale⌋₊
    ⌊lowerClamp theta (k + 1) * grid.scale⌋₊
  have upper := min_le_right grid.size ⌈weightUpdate theta k bounds.upperValue * grid.scale⌉₊
  dsimp only [WeightBounds.diameter] at ceiling
  dsimp [WeightBounds.diameter, WeightBounds.next]
  omega

theorem WeightBounds.next_diameter_le_succ {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (resolved : theta.val ≤ grid.scale) :
    bounds.next.diameter ≤ bounds.diameter + 1 := by
  have shrinks := mul_le_of_le_one_left (Nat.cast_nonneg bounds.diameter)
    (contraction_le_one theta k)
  have ceiling : ⌈contraction theta k * bounds.diameter⌉₊ ≤ bounds.diameter :=
    Nat.ceil_le.mpr shrinks
  have bound := bounds.next_diameter resolved
  omega

theorem Grid.weights_diameter (grid : Grid) (theta : Stiffness) (resolved : theta.val ≤ grid.scale)
    (k : Nat) : (grid.weights theta k).diameter ≤ k := by
  induction k with
  | zero => simp [Grid.weights, WeightBounds.initial, WeightBounds.diameter]
  | succ k ih =>
    exact le_trans ((grid.weights theta k).next_diameter_le_succ resolved) (Nat.add_le_add_right ih 1)

private theorem contraction_early (theta : Stiffness) (k s : Nat) (positive : 1 ≤ s)
    (square : theta.val ≤ (s : ℚ) ^ 2) (early : (k + 1 : ℚ) + s ≤ theta.val) :
    contraction theta k * s ≤ (s : ℚ) - 1 := by
  have degree : (0 : ℚ) < k + 1 := by positivity
  have thetaPositive : 0 < theta.val := by nlinarith [(Nat.cast_nonneg s : (0 : ℚ) ≤ s)]
  have before : (k + 1 : ℚ) ≤ theta.val := by nlinarith [(Nat.cast_nonneg s : (0 : ℚ) ≤ s)]
  rw [contraction, if_pos before, div_mul_eq_mul_div]
  apply (div_le_iff₀ thetaPositive).mpr
  have sPositive : (1 : ℚ) ≤ s := by exact_mod_cast positive
  nlinarith [mul_le_mul_of_nonneg_right early (by linarith : (0 : ℚ) ≤ s)]

private theorem contraction_late (theta : Stiffness) (k s : Nat) (positive : 1 ≤ s)
    (square : theta.val ≤ (s : ℚ) ^ 2) (late : theta.val + s ≤ (k + 1 : ℚ)) :
    contraction theta k * (3 * s) ≤ (3 * s : ℚ) - 1 := by
  have sPositive : (1 : ℚ) ≤ s := by exact_mod_cast positive
  have after : ¬ (k + 1 : ℚ) ≤ theta.val := by linarith
  rw [contraction, if_neg after, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < k + 1)).mpr
  have factor : 0 ≤ (3 * s : ℚ) - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right late factor]

private theorem diameter_barrier (theta : Stiffness) (width : Nat → Nat) (s : Nat)
    (positive : 1 ≤ s) (square : theta.val ≤ (s : ℚ) ^ 2) (initial : width 0 = 0)
    (step : ∀ k, width (k + 1) ≤ 1 + ⌈contraction theta k * width k⌉₊) :
    ∀ k, width k ≤ 3 * s := by
  have growth : ∀ k, width (k + 1) ≤ width k + 1 := by
    intro k
    have ceil : ⌈contraction theta k * width k⌉₊ ≤ width k := Nat.ceil_le.mpr
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (contraction_le_one theta k))
    have bound := step k
    omega
  let early := ⌊theta.val⌋₊ - s
  have earlyBound : ∀ k, k ≤ early → width k ≤ s := by
    intro k
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      intro inside
      have preceding := ih (by omega)
      have index : k + 1 + s ≤ ⌊theta.val⌋₊ := by change k + 1 ≤ ⌊theta.val⌋₊ - s at inside; omega
      have indexReal : (k + 1 : ℚ) + s ≤ theta.val := by
        have castIndex : (k + 1 : ℚ) + s ≤ (⌊theta.val⌋₊ : ℚ) := by exact_mod_cast index
        exact le_trans castIndex (Nat.floor_le theta.property)
      have image := le_trans (mul_le_mul_of_nonneg_left
        (show (width k : ℚ) ≤ s by exact_mod_cast preceding) (contraction_nonneg theta k))
        (contraction_early theta k s positive square indexReal)
      have ceiling : ⌈contraction theta k * width k⌉₊ ≤ s - 1 := by
        apply Nat.ceil_le.mpr
        simpa [Nat.cast_sub positive] using image
      have bound := step k
      omega
  have central : ∀ k, width k ≤ s + (k - early) := by
    intro k
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      by_cases before : k + 1 ≤ early
      · exact le_trans (earlyBound (k + 1) before) (Nat.le_add_right _ _)
      · have bound := growth k
        omega
  intro k
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    by_cases middle : k + 1 ≤ early + 2 * s
    · have bound := central (k + 1)
      omega
    · have late : theta.val + s ≤ (k + 1 : ℚ) := by
        have floor := Nat.lt_floor_add_one theta.val
        by_cases enough : s ≤ ⌊theta.val⌋₊
        · have index : ⌊theta.val⌋₊ + s + 1 ≤ k + 1 := by change ¬ k + 1 ≤ (⌊theta.val⌋₊ - s) + 2 * s at middle; omega
          have castIndex : (⌊theta.val⌋₊ : ℚ) + s + 1 ≤ (k + 1 : ℚ) := by exact_mod_cast index
          linarith
        · have index : 2 * s < k + 1 := by change ¬ k + 1 ≤ (⌊theta.val⌋₊ - s) + 2 * s at middle; omega
          have castIndex : (2 * s : ℚ) < k + 1 := by exact_mod_cast index
          have castFloor : (⌊theta.val⌋₊ : ℚ) + 1 ≤ s := by exact_mod_cast (show ⌊theta.val⌋₊ + 1 ≤ s by omega)
          linarith
      have image := le_trans (mul_le_mul_of_nonneg_left
        (show (width k : ℚ) ≤ 3 * s by exact_mod_cast ih) (contraction_nonneg theta k))
        (contraction_late theta k s positive square late)
      have ceiling : ⌈contraction theta k * width k⌉₊ ≤ 3 * s - 1 := by
        apply Nat.ceil_le.mpr
        simpa [Nat.cast_sub (show 1 ≤ 3 * s by omega)] using image
      have bound := step k
      omega

def widthScale (theta : Stiffness) : Nat := Nat.sqrt (⌈theta.val⌉₊ - 1) + 1

theorem widthScale_positive (theta : Stiffness) : 1 ≤ widthScale theta := by
  unfold widthScale
  omega

theorem widthScale_square (theta : Stiffness) : theta.val ≤ (widthScale theta : ℚ) ^ 2 := by
  have bound := Nat.lt_succ_sqrt' (⌈theta.val⌉₊ - 1)
  rw [Nat.succ_eq_add_one] at bound
  have ceil : ⌈theta.val⌉₊ ≤ widthScale theta ^ 2 := by change ⌈theta.val⌉₊ ≤ (Nat.sqrt (⌈theta.val⌉₊ - 1) + 1) ^ 2; omega
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast ceil)

theorem widthScale_minimal (theta : Stiffness) (positive : 0 < theta.val) :
    ((widthScale theta - 1 : Nat) : ℚ) ^ 2 < theta.val := by
  have ceilPositive : 0 < ⌈theta.val⌉₊ := Nat.ceil_pos.mpr positive
  have below := Nat.sqrt_le' (⌈theta.val⌉₊ - 1)
  by_contra falseBound
  have bound : ⌈theta.val⌉₊ ≤ (widthScale theta - 1) ^ 2 := by
    apply Nat.ceil_le.mpr
    exact_mod_cast le_of_not_gt falseBound
  simp only [widthScale, Nat.add_sub_cancel] at bound
  omega

theorem Grid.weights_envelope (grid : Grid) (theta : Stiffness)
    (resolved : theta.val ≤ grid.scale) (k : Nat) :
    (grid.weights theta k).diameter ≤ min k (3 * widthScale theta) := by
  apply le_min (grid.weights_diameter theta resolved k)
  exact diameter_barrier theta (fun n => (grid.weights theta n).diameter) (widthScale theta)
    (widthScale_positive theta) (widthScale_square theta)
    (by simp [Grid.weights, WeightBounds.diameter, WeightBounds.initial])
    (fun n => (grid.weights theta n).next_diameter resolved) k

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.contraction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.contraction_nonneg

/-- info: 'Navier.Endpoint.Uniformization.contraction_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.contraction_le_one

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.image_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.image_diameter

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.diameter_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.diameter_value

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.next_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.next_diameter

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.next_diameter_le_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.next_diameter_le_succ

/-- info: 'Navier.Endpoint.Uniformization.Grid.weights_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.weights_diameter

/-- info: 'Navier.Endpoint.Uniformization.widthScale_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.widthScale_positive

/-- info: 'Navier.Endpoint.Uniformization.widthScale_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.widthScale_square

/-- info: 'Navier.Endpoint.Uniformization.widthScale_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.widthScale_minimal

/-- info: 'Navier.Endpoint.Uniformization.Grid.weights_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.weights_envelope
