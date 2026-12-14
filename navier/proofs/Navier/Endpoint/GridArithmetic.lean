import Navier.Endpoint.IntegerCapacity

/-! Bounded grid values and substochastic two-input arithmetic. -/

namespace Navier.Endpoint.Uniformization

abbrev GridValue (grid : Grid) := { value : Nat // value ≤ grid.size }
abbrev GridVector (grid : Grid) (cells : Nat) := Fin cells → GridValue grid

def Grid.divisor (grid : Grid) : PositiveDivisor := ⟨grid.size, pow_pos (by decide) _⟩

def GridValue.value {grid : Grid} (value : GridValue grid) : ℚ := (value.val : ℚ) / grid.scale

theorem GridValue.nonnegative {grid : Grid} (value : GridValue grid) : 0 ≤ value.value :=
  div_nonneg (Nat.cast_nonneg _) grid.scale_positive.le

theorem GridValue.bounded {grid : Grid} (value : GridValue grid) : value.value ≤ 1 := by
  apply (div_le_one grid.scale_positive).mpr
  change (value.val : ℚ) ≤ (grid.size : ℚ)
  exact_mod_cast value.property

theorem GridValue.fits {grid : Grid} (value : GridValue grid) : value.val < 2 ^ (grid.precision + 1) :=
  value.property.trans_lt grid.size_fits

def GridValue.round (grid : Grid) (value : ℚ) (nonnegative : 0 ≤ value) (bounded : value ≤ 1) : GridValue grid :=
  ⟨⌊value * grid.scale⌋₊, by
    have floor := Nat.floor_le (mul_nonneg nonnegative grid.scale_positive.le)
    have upper : value * grid.scale ≤ grid.scale := by nlinarith [grid.scale_positive]
    have bound : (⌊value * grid.scale⌋₊ : ℚ) ≤ (grid.size : ℚ) := floor.trans upper
    exact_mod_cast bound⟩

theorem GridValue.round_value (grid : Grid) (value : ℚ) (nonnegative : 0 ≤ value) (bounded : value ≤ 1) :
    (GridValue.round grid value nonnegative bounded).value = grid.down value := rfl

structure GridMix (grid : Grid) where
  first : Nat
  second : Nat
  bounded : first + second ≤ grid.size

def GridMix.numerator {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) : Nat :=
  mix.first * x.val + mix.second * y.val

theorem GridMix.numerator_le {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    mix.numerator x y ≤ grid.size * grid.size := by
  calc
    _ ≤ mix.first * grid.size + mix.second * grid.size :=
      Nat.add_le_add (Nat.mul_le_mul_left _ x.property) (Nat.mul_le_mul_left _ y.property)
    _ = (mix.first + mix.second) * grid.size := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ mix.bounded

def GridMix.division {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    Division (mix.numerator x y) grid.divisor := Division.compute _ _

def GridMix.apply {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) : GridValue grid :=
  ⟨(mix.division x y).quotient,
    (mix.division x y).quotient_le_ceiling.trans (((mix.division x y).ceiling_le grid.size).mpr (mix.numerator_le x y))⟩

theorem GridMix.scaled_value {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    (mix.numerator x y : ℚ) / grid.size =
      ((mix.first : ℚ) / grid.scale * x.value + (mix.second : ℚ) / grid.scale * y.value) * grid.scale := by
  have positive := grid.scale_positive
  dsimp [numerator, GridValue.value, Grid.scale] at *
  push_cast
  field_simp

theorem GridMix.apply_value {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    (mix.apply x y).value =
      grid.down ((mix.first : ℚ) / grid.scale * x.value + (mix.second : ℚ) / grid.scale * y.value) := by
  change ((mix.division x y).quotient : ℚ) / grid.scale = _
  rw [← Division.floor_eq]
  change (⌊(mix.numerator x y : ℚ) / grid.size⌋₊ : ℚ) / grid.scale = _
  rw [mix.scaled_value]
  rfl

theorem Grid.square_fits (grid : Grid) : grid.size * grid.size < 2 ^ (grid.precision + grid.precision + 1) := by
  simpa only [Grid.size, pow_add] using (Grid.size_fits ⟨grid.precision + grid.precision⟩)

theorem GridMix.operands_fit {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    mix.first * x.val < 2 ^ (grid.precision + grid.precision + 1) ∧
    mix.second * y.val < 2 ^ (grid.precision + grid.precision + 1) ∧
    mix.numerator x y < 2 ^ (grid.precision + grid.precision + 1) := by
  have total := (mix.numerator_le x y).trans_lt grid.square_fits
  exact ⟨(Nat.le_add_right _ _).trans_lt total, (Nat.le_add_left _ _).trans_lt total, total⟩

theorem GridMix.coefficients_fit {grid : Grid} (mix : GridMix grid) :
    mix.first < 2 ^ (grid.precision + 1) ∧ mix.second < 2 ^ (grid.precision + 1) := by
  have total := mix.bounded.trans_lt grid.size_fits
  exact ⟨(Nat.le_add_right _ _).trans_lt total, (Nat.le_add_left _ _).trans_lt total⟩

theorem GridMix.division_fits {grid : Grid} (mix : GridMix grid) (x y : GridValue grid) :
    (mix.division x y).quotient < 2 ^ (grid.precision + 1) ∧
    (mix.division x y).remainder < 2 ^ grid.precision :=
  ⟨(mix.apply x y).fits, (mix.division x y).reduced⟩

def GridMix.stencil {grid : Grid} (mix : GridMix grid) {cells : Nat}
    (values : GridVector grid cells) : GridVector grid cells := fun i =>
  mix.apply (values ((finRotate cells).symm i)) (values (finRotate cells i))

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.GridValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue

/-- info: 'Navier.Endpoint.Uniformization.GridVector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridVector

/-- info: 'Navier.Endpoint.Uniformization.Grid.divisor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.divisor

/-- info: 'Navier.Endpoint.Uniformization.GridValue.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.value

/-- info: 'Navier.Endpoint.Uniformization.GridValue.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.nonnegative

/-- info: 'Navier.Endpoint.Uniformization.GridValue.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.bounded

/-- info: 'Navier.Endpoint.Uniformization.GridValue.fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.fits

/-- info: 'Navier.Endpoint.Uniformization.GridValue.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.round

/-- info: 'Navier.Endpoint.Uniformization.GridValue.round_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridValue.round_value

/-- info: 'Navier.Endpoint.Uniformization.GridMix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix

/-- info: 'Navier.Endpoint.Uniformization.GridMix.numerator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.numerator

/-- info: 'Navier.Endpoint.Uniformization.GridMix.numerator_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.numerator_le

/-- info: 'Navier.Endpoint.Uniformization.GridMix.division' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.division

/-- info: 'Navier.Endpoint.Uniformization.GridMix.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.apply

/-- info: 'Navier.Endpoint.Uniformization.GridMix.scaled_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.scaled_value

/-- info: 'Navier.Endpoint.Uniformization.GridMix.apply_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.apply_value

/-- info: 'Navier.Endpoint.Uniformization.Grid.square_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.square_fits

/-- info: 'Navier.Endpoint.Uniformization.GridMix.operands_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.operands_fit

/-- info: 'Navier.Endpoint.Uniformization.GridMix.coefficients_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.coefficients_fit

/-- info: 'Navier.Endpoint.Uniformization.GridMix.division_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.division_fits

/-- info: 'Navier.Endpoint.Uniformization.GridMix.stencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.GridMix.stencil
