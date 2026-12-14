import Navier.Endpoint.IntegerWeights

/-! Operand bounds precede any choice of native register layout. -/

namespace Navier.Endpoint.Uniformization

structure EncodingCapacity {theta : Stiffness} (encoding : StiffnessEncoding theta) (bits : Nat) : Prop where
  numerator : encoding.numerator < 2 ^ bits
  denominator : encoding.denominator.val < 2 ^ bits

theorem Grid.size_fits (grid : Grid) : grid.size < 2 ^ (grid.precision + 1) := by
  have positive : 0 < grid.size := pow_pos (by decide) _
  simp only [Grid.size, pow_succ] at *
  omega

theorem WeightBounds.endpoints_fit {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) :
    bounds.lower < 2 ^ (grid.precision + 1) ∧ bounds.upper < 2 ^ (grid.precision + 1) := by
  have upper := bounds.bounded.trans_lt grid.size_fits
  exact ⟨bounds.ordered.trans_lt upper, upper⟩

theorem StiffnessEncoding.product_fits {theta : Stiffness} {encoding : StiffnessEncoding theta} {bits : Nat}
    (capacity : EncodingCapacity encoding bits) (grid : Grid) (value : Nat) (bounded : value ≤ grid.size) :
    encoding.numerator * value < 2 ^ (bits + grid.precision) := by
  have positive : 0 < grid.size := pow_pos (by decide) _
  calc
    encoding.numerator * value ≤ encoding.numerator * grid.size := Nat.mul_le_mul_left _ bounded
    _ < 2 ^ bits * grid.size := Nat.mul_lt_mul_of_pos_right capacity.numerator positive
    _ = _ := by rw [pow_add]; rfl

theorem StiffnessEncoding.scalarNumerator_fits {theta : Stiffness} {encoding : StiffnessEncoding theta} {bits : Nat}
    (capacity : EncodingCapacity encoding bits) (grid : Grid) (value : Nat) (bounded : value ≤ grid.size) :
    encoding.scalarNumerator grid value < 2 ^ (bits + grid.precision + grid.precision) := by
  have positive : 0 < grid.size := pow_pos (by decide) _
  have product := Nat.mul_lt_mul_of_pos_right (StiffnessEncoding.product_fits capacity grid value bounded) positive
  simpa only [scalarNumerator, pow_add, Grid.size] using product

theorem StiffnessEncoding.degreeProduct_fits {theta : Stiffness} {encoding : StiffnessEncoding theta}
    {bits degreeBits : Nat} (capacity : EncodingCapacity encoding bits) (n : Nat) (degree : n < 2 ^ degreeBits) :
    n * encoding.denominator.val < 2 ^ (degreeBits + bits) := by
  calc
    n * encoding.denominator.val < 2 ^ degreeBits * encoding.denominator.val :=
      Nat.mul_lt_mul_of_pos_right degree encoding.denominator.property
    _ ≤ 2 ^ degreeBits * 2 ^ bits := Nat.mul_le_mul_left _ capacity.denominator.le
    _ = _ := (pow_add _ _ _).symm

theorem StiffnessEncoding.scaledDegree_fits {theta : Stiffness} {encoding : StiffnessEncoding theta}
    {bits degreeBits : Nat} (capacity : EncodingCapacity encoding bits) (grid : Grid)
    (n : Nat) (degree : n < 2 ^ degreeBits) :
    n * encoding.denominator.val * grid.size < 2 ^ (degreeBits + bits + grid.precision) := by
  have product := Nat.mul_lt_mul_of_pos_right (StiffnessEncoding.degreeProduct_fits capacity n degree)
    (show 0 < grid.size from pow_pos (by decide) _)
  simpa only [pow_add, Grid.size] using product

theorem StiffnessEncoding.scalarDivisor_fits {theta : Stiffness} {encoding : StiffnessEncoding theta}
    {bits degreeBits : Nat} (capacity : EncodingCapacity encoding bits) (grid : Grid)
    (k value : Nat) (degree : k + 1 < 2 ^ degreeBits) (bounded : value ≤ grid.size) :
    (encoding.scalarDivisor grid k value).val < 2 ^ (degreeBits + bits + grid.precision + 1) := by
  have first := StiffnessEncoding.scaledDegree_fits capacity grid (k + 1) degree
  have second := StiffnessEncoding.product_fits capacity grid value bounded
  have widen : 2 ^ (bits + grid.precision) ≤ (2 : Nat) ^ (degreeBits + bits + grid.precision) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have sum := Nat.add_lt_add first (second.trans_le widen)
  simpa only [scalarDivisor, pow_succ, Nat.mul_two] using sum

theorem StiffnessEncoding.clampNumerator_fits {theta : Stiffness} {encoding : StiffnessEncoding theta}
    {bits : Nat} (capacity : EncodingCapacity encoding bits) (grid : Grid) (n : Nat) :
    (encoding.numerator - n * encoding.denominator.val) * grid.size < 2 ^ (bits + grid.precision) := by
  calc
    (encoding.numerator - n * encoding.denominator.val) * grid.size ≤ encoding.numerator * grid.size :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ < _ := StiffnessEncoding.product_fits capacity grid grid.size le_rfl

theorem StiffnessEncoding.ceiling_bounded {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) : (encoding.divide grid k value).ceiling ≤ grid.size := by
  apply ((encoding.divide grid k value).ceiling_le grid.size).mpr
  change encoding.numerator * value * grid.size ≤
    grid.size * ((k + 1) * encoding.denominator.val * grid.size + encoding.numerator * value)
  calc
    _ = grid.size * (encoding.numerator * value) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem StiffnessEncoding.divide_fits {theta : Stiffness} {encoding : StiffnessEncoding theta} {bits : Nat}
    (capacity : EncodingCapacity encoding bits) (grid : Grid) (k value : Nat) (bounded : value ≤ grid.size) :
    (encoding.divide grid k value).quotient < 2 ^ (bits + grid.precision + grid.precision) ∧
    (encoding.divide grid k value).ceiling < 2 ^ (bits + grid.precision + grid.precision) :=
  (encoding.divide grid k value).fits _ (StiffnessEncoding.scalarNumerator_fits capacity grid value bounded)

theorem StiffnessEncoding.clamp_bounded {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (n : Nat) : encoding.clamp grid n ≤ grid.size := by
  unfold clamp
  split_ifs with before
  · apply (Division.quotient_le_ceiling _).trans
    apply (Division.ceiling_le _ _).mpr
    exact (Nat.mul_le_mul_right grid.size (Nat.sub_le _ _)).trans_eq (Nat.mul_comm _ _)
  · exact Nat.zero_le _

structure ScalarOperandsFit {theta : Stiffness} (encoding : StiffnessEncoding theta) (grid : Grid)
    (k value inputBits degreeBits : Nat) : Prop where
  degreeProduct : (k + 1) * encoding.denominator.val < 2 ^ (degreeBits + inputBits)
  scaledDegree : (k + 1) * encoding.denominator.val * grid.size < 2 ^ (degreeBits + inputBits + grid.precision)
  product : encoding.numerator * value < 2 ^ (inputBits + grid.precision)
  numerator : encoding.scalarNumerator grid value < 2 ^ (inputBits + grid.precision + grid.precision)
  divisor : (encoding.scalarDivisor grid k value).val < 2 ^ (degreeBits + inputBits + grid.precision + 1)
  remainder : (encoding.divide grid k value).remainder < 2 ^ (degreeBits + inputBits + grid.precision + 1)
  quotient : (encoding.divide grid k value).quotient < 2 ^ (grid.precision + 1)
  ceiling : (encoding.divide grid k value).ceiling < 2 ^ (grid.precision + 1)

theorem EncodingCapacity.operands_fit {theta : Stiffness} {encoding : StiffnessEncoding theta} {bits degreeBits : Nat}
    (capacity : EncodingCapacity encoding bits) (grid : Grid) (k value : Nat)
    (degree : k + 1 < 2 ^ degreeBits) (bounded : value ≤ grid.size) :
    ScalarOperandsFit encoding grid k value bits degreeBits := by
  have divisor := StiffnessEncoding.scalarDivisor_fits capacity grid k value degree bounded
  have ceiling := (encoding.ceiling_bounded grid k value).trans_lt grid.size_fits
  exact {
    degreeProduct := StiffnessEncoding.degreeProduct_fits capacity (k + 1) degree
    scaledDegree := StiffnessEncoding.scaledDegree_fits capacity grid (k + 1) degree
    product := StiffnessEncoding.product_fits capacity grid value bounded
    numerator := StiffnessEncoding.scalarNumerator_fits capacity grid value bounded
    divisor := divisor
    remainder := lt_trans (encoding.divide grid k value).reduced divisor
    quotient := (encoding.divide grid k value).quotient_le_ceiling.trans_lt ceiling
    ceiling := ceiling }

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.EncodingCapacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.EncodingCapacity

/-- info: 'Navier.Endpoint.Uniformization.Grid.size_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.size_fits

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.endpoints_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.endpoints_fit

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.product_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.product_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scalarNumerator_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scalarNumerator_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.degreeProduct_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.degreeProduct_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scaledDegree_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scaledDegree_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scalarDivisor_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scalarDivisor_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.clampNumerator_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.clampNumerator_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.ceiling_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.ceiling_bounded

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.divide_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.divide_fits

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.clamp_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.clamp_bounded

/-- info: 'Navier.Endpoint.Uniformization.ScalarOperandsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ScalarOperandsFit

/-- info: 'Navier.Endpoint.Uniformization.EncodingCapacity.operands_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.EncodingCapacity.operands_fit
