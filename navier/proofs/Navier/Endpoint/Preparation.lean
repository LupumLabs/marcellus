import Navier.Endpoint.VectorPlan

/-! Positive normalization scales and unit-interval fractions prepare bounded grid values. -/

namespace Navier.Endpoint.Uniformization

structure ScaleEncoding (scale : ℚ) where
  numerator : PositiveDivisor
  denominator : PositiveDivisor
  denotes : (numerator.val : ℚ) / denominator.val = scale

def ScaleEncoding.canonical (scale : ℚ) (positive : 0 < scale) : ScaleEncoding scale where
  numerator := ⟨scale.num.natAbs, Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr positive))⟩
  denominator := ⟨scale.den, scale.pos⟩
  denotes := by
    have nonnegative := (Rat.num_pos.mpr positive).le
    have numerator : (scale.num.natAbs : ℚ) = scale.num := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg nonnegative)
    rw [numerator]
    exact scale.num_div_den

structure ScaleCapacity {scale : ℚ} (encoding : ScaleEncoding scale) (bits : Nat) : Prop where
  numerator : encoding.numerator.val < 2 ^ bits
  denominator : encoding.denominator.val < 2 ^ bits

def ScaleEncoding.bits {scale : ℚ} (encoding : ScaleEncoding scale) : Nat :=
  max encoding.numerator.val.size encoding.denominator.val.size

theorem ScaleEncoding.capacity {scale : ℚ} (encoding : ScaleEncoding scale) : ScaleCapacity encoding encoding.bits :=
  ⟨(Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)),
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))⟩

structure UnitEncoding (value : ℚ) where
  numerator : Nat
  denominator : PositiveDivisor
  denotes : (numerator : ℚ) / denominator.val = value
  bounded : numerator ≤ denominator.val

def UnitEncoding.ofFraction (value : ℚ) (numerator : Nat) (denominator : PositiveDivisor)
    (denotes : (numerator : ℚ) / denominator.val = value) (bounded : value ≤ 1) : UnitEncoding value where
  numerator := numerator
  denominator := denominator
  denotes := denotes
  bounded := by
    have positive : (0 : ℚ) < denominator.val := by exact_mod_cast denominator.property
    have bound := (div_le_one positive).mp (denotes.le.trans bounded)
    exact_mod_cast bound

def UnitEncoding.division {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) :
    Division (encoding.numerator * grid.size) encoding.denominator := Division.compute _ _

def UnitEncoding.units {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) : GridValue grid :=
  ⟨(encoding.division grid).quotient, (encoding.division grid).quotient_le_ceiling.trans
    (((encoding.division grid).ceiling_le grid.size).mpr (by
      exact (Nat.mul_le_mul_right grid.size encoding.bounded).trans_eq (Nat.mul_comm _ _)))⟩

theorem UnitEncoding.units_val {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) :
    (encoding.units grid).val = ⌊value * grid.scale⌋₊ := by
  change (encoding.division grid).quotient = _
  rw [← Division.floor_eq]
  congr 1
  calc
    _ = ((encoding.numerator : ℚ) / encoding.denominator.val) * grid.scale := by
      change ((encoding.numerator * grid.size : Nat) : ℚ) / encoding.denominator.val =
        (encoding.numerator : ℚ) / encoding.denominator.val * grid.size
      push_cast
      ring
    _ = _ := congrArg (fun q : ℚ => q * grid.scale) encoding.denotes

theorem UnitEncoding.units_eq {value : ℚ} (encoding : UnitEncoding value) (grid : Grid)
    (nonnegative : 0 ≤ value) (bounded : value ≤ 1) :
    encoding.units grid = GridValue.round grid value nonnegative bounded :=
  Subtype.ext (encoding.units_val grid)

theorem UnitEncoding.numerator_fits {value : ℚ} (encoding : UnitEncoding value) {bits : Nat}
    (capacity : encoding.denominator.val < 2 ^ bits) : encoding.numerator < 2 ^ bits :=
  encoding.bounded.trans_lt capacity

theorem UnitEncoding.product_fits {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) {bits : Nat}
    (capacity : encoding.denominator.val < 2 ^ bits) : encoding.numerator * grid.size < 2 ^ (bits + grid.precision) := by
  have bound := Nat.mul_lt_mul_of_pos_right (encoding.numerator_fits capacity) grid.divisor.property
  simpa only [Grid.divisor, Grid.size, pow_add] using bound

theorem UnitEncoding.division_fits {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) {bits : Nat}
    (capacity : encoding.denominator.val < 2 ^ bits) :
    (encoding.division grid).quotient < 2 ^ (grid.precision + 1) ∧
    (encoding.division grid).remainder < 2 ^ bits :=
  ⟨(encoding.units grid).fits, lt_trans (encoding.division grid).reduced capacity⟩

structure UnitOperandsFit {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) (bits : Nat) : Prop where
  numerator : encoding.numerator < 2 ^ bits
  denominator : encoding.denominator.val < 2 ^ bits
  product : encoding.numerator * grid.size < 2 ^ (bits + grid.precision)
  quotient : (encoding.division grid).quotient < 2 ^ (grid.precision + 1)
  remainder : (encoding.division grid).remainder < 2 ^ bits

theorem UnitEncoding.operands_fit {value : ℚ} (encoding : UnitEncoding value) (grid : Grid) {bits : Nat}
    (capacity : encoding.denominator.val < 2 ^ bits) : UnitOperandsFit encoding grid bits :=
  ⟨encoding.numerator_fits capacity, capacity, encoding.product_fits grid capacity,
    (encoding.division_fits grid capacity).1, (encoding.division_fits grid capacity).2⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.ScaleEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScaleEncoding

/-- info: 'Navier.Endpoint.Uniformization.ScaleEncoding.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScaleEncoding.canonical

/-- info: 'Navier.Endpoint.Uniformization.ScaleCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScaleCapacity

/-- info: 'Navier.Endpoint.Uniformization.ScaleEncoding.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScaleEncoding.bits

/-- info: 'Navier.Endpoint.Uniformization.ScaleEncoding.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScaleEncoding.capacity

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.ofFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.ofFraction

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.division

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.units

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.units_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.units_val

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.units_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.units_eq

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.numerator_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.numerator_fits

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.product_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.product_fits

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.division_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.division_fits

/-- info: 'Navier.Endpoint.Uniformization.UnitOperandsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitOperandsFit

/-- info: 'Navier.Endpoint.Uniformization.UnitEncoding.operands_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.UnitEncoding.operands_fit
