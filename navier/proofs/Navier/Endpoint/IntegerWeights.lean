import Navier.Endpoint.Division

/-! Integer operands realize the clamped scalar recurrence without rational division. -/

namespace Navier.Endpoint.Uniformization

structure StiffnessEncoding (theta : Stiffness) where
  numerator : Nat
  denominator : PositiveDivisor
  denotes : (numerator : ℚ) / denominator.val = theta.val

def StiffnessEncoding.canonical (theta : Stiffness) : StiffnessEncoding theta where
  numerator := theta.val.num.natAbs
  denominator := ⟨theta.val.den, theta.val.pos⟩
  denotes := by
    have nonnegative := Rat.num_nonneg.mpr theta.property
    have numerator : (theta.val.num.natAbs : ℚ) = theta.val.num := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg nonnegative)
    rw [numerator]
    exact theta.val.num_div_den

def StiffnessEncoding.scalarNumerator {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (value : Nat) : Nat := encoding.numerator * value * grid.size

def StiffnessEncoding.scalarDivisor {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) : PositiveDivisor :=
  ⟨(k + 1) * encoding.denominator.val * grid.size + encoding.numerator * value, by
    have gridPositive : 0 < grid.size := pow_pos (by decide) _
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) encoding.denominator.property) gridPositive)
      (Nat.le_add_right _ _)⟩

def StiffnessEncoding.divide {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) : Division (encoding.scalarNumerator grid value) (encoding.scalarDivisor grid k value) :=
  Division.compute _ _

theorem StiffnessEncoding.scalar_value {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) :
    (encoding.scalarNumerator grid value : ℚ) / (encoding.scalarDivisor grid k value).val =
      weightUpdate theta k ((value : ℚ) / grid.scale) * grid.scale := by
  have denominator : (0 : ℚ) < encoding.denominator.val := by exact_mod_cast encoding.denominator.property
  have size : (0 : ℚ) < grid.size := grid.scale_positive
  have positive : (0 : ℚ) < (k + 1 : Nat) * encoding.denominator.val * grid.size + encoding.numerator * value := by
    exact_mod_cast (encoding.scalarDivisor grid k value).property
  change ((encoding.numerator * value * grid.size : Nat) : ℚ) /
      ((k + 1) * encoding.denominator.val * grid.size + encoding.numerator * value : Nat) =
    theta.val * ((value : ℚ) / (grid.size : ℚ)) /
      ((k : ℚ) + 1 + theta.val * ((value : ℚ) / (grid.size : ℚ))) * (grid.size : ℚ)
  rw [← encoding.denotes]
  push_cast
  field_simp

def StiffnessEncoding.clamp {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (n : Nat) : Nat :=
  if before : n * encoding.denominator.val < encoding.numerator then
    (Division.compute ((encoding.numerator - n * encoding.denominator.val) * grid.size)
      ⟨encoding.numerator, lt_of_le_of_lt (Nat.zero_le _) before⟩).quotient
  else 0

theorem StiffnessEncoding.clamp_eq {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (n : Nat) : encoding.clamp grid n = ⌊lowerClamp theta n * grid.scale⌋₊ := by
  have denominator : (0 : ℚ) < encoding.denominator.val := by exact_mod_cast encoding.denominator.property
  have domain : (n : ℚ) < theta.val ↔ n * encoding.denominator.val < encoding.numerator := by
    rw [← encoding.denotes, lt_div_iff₀ denominator]
    exact_mod_cast Iff.rfl
  unfold clamp lowerClamp
  split_ifs with before rationalBefore rationalBefore
  · rw [← Division.floor_eq]
    congr 1
    have numerator : (0 : ℚ) < encoding.numerator := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) before
    rw [Nat.cast_mul, Nat.cast_sub before.le, Nat.cast_mul, ← encoding.denotes]
    change ((encoding.numerator : ℚ) - n * encoding.denominator.val) * grid.scale / encoding.numerator = _
    field_simp
  · exact (rationalBefore (domain.mpr before)).elim
  · exact (before (domain.mp rationalBefore)).elim
  · simp

theorem StiffnessEncoding.quotient_eq {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) :
    (encoding.divide grid k value).quotient = ⌊weightUpdate theta k ((value : ℚ) / grid.scale) * grid.scale⌋₊ := by
  rw [← Division.floor_eq, encoding.scalar_value]

theorem StiffnessEncoding.ceiling_eq {theta : Stiffness} (encoding : StiffnessEncoding theta)
    (grid : Grid) (k value : Nat) :
    (encoding.divide grid k value).ceiling = ⌈weightUpdate theta k ((value : ℚ) / grid.scale) * grid.scale⌉₊ := by
  rw [← Division.ceiling_eq, encoding.scalar_value]

def WeightBounds.nextInteger {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (encoding : StiffnessEncoding theta) : WeightBounds grid theta (k + 1) where
  lower := max (encoding.divide grid k bounds.lower).quotient (encoding.clamp grid (k + 1))
  upper := min grid.size (encoding.divide grid k bounds.upper).ceiling
  below := by
    rw [encoding.quotient_eq, encoding.clamp_eq]
    exact bounds.next.below
  above := by
    rw [encoding.ceiling_eq]
    exact bounds.next.above
  bounded := Nat.min_le_left _ _
  clamped := by
    rw [encoding.quotient_eq, encoding.clamp_eq]
    exact bounds.next.clamped

theorem WeightBounds.nextInteger_eq {grid : Grid} {theta : Stiffness} {k : Nat}
    (bounds : WeightBounds grid theta k) (encoding : StiffnessEncoding theta) : bounds.nextInteger encoding = bounds.next := by
  unfold nextInteger next
  simp only [encoding.quotient_eq, encoding.ceiling_eq, encoding.clamp_eq, lowerValue, upperValue]

def Grid.integerWeights (grid : Grid) (theta : Stiffness) (encoding : StiffnessEncoding theta) :
    (k : Nat) → WeightBounds grid theta k
  | 0 => WeightBounds.initial grid theta
  | k + 1 => (grid.integerWeights theta encoding k).nextInteger encoding

theorem Grid.integerWeights_eq (grid : Grid) (theta : Stiffness) (encoding : StiffnessEncoding theta) (k : Nat) :
    grid.integerWeights theta encoding k = grid.weights theta k := by
  induction k with
  | zero => rfl
  | succ k previous =>
    simp only [integerWeights, weights, previous, WeightBounds.nextInteger_eq]

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.canonical

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scalarNumerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scalarNumerator

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scalarDivisor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scalarDivisor

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.divide

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.scalar_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.scalar_value

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.clamp

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.clamp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.clamp_eq

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.quotient_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.quotient_eq

/-- info: 'Navier.Endpoint.Uniformization.StiffnessEncoding.ceiling_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.StiffnessEncoding.ceiling_eq

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.nextInteger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.nextInteger

/-- info: 'Navier.Endpoint.Uniformization.WeightBounds.nextInteger_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.WeightBounds.nextInteger_eq

/-- info: 'Navier.Endpoint.Uniformization.Grid.integerWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.integerWeights

/-- info: 'Navier.Endpoint.Uniformization.Grid.integerWeights_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Grid.integerWeights_eq
