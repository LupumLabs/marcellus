import Navier.Arithmetic.Signed

/-!
Exact three-factor binary64 magnitudes and capacity on the degree-three lattice.
The 17-term budget is a numerical premise, not a claim about a production row.
No source triple-product or row-enumeration correspondence is established here.
-/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed

namespace Navier.SourceProofs.Arithmetic.TripleCapacity

set_option exponentiation.threshold 8192

/-- Integer numerator for three decoded magnitudes, in units of `2⁻³²²²`. -/
def tripleMagnitude (left middle right : binary64.Nonnegative) : Nat :=
  scaledMagnitude left * scaledMagnitude middle * scaledMagnitude right

theorem significand_product_bound (left middle right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (middle_valid : MagnitudeValid middle)
    (right_valid : MagnitudeValid right) :
    left.significand.val * middle.significand.val * right.significand.val < 2 ^ 159 := by
  have pair : left.significand.val * middle.significand.val < 2 ^ 106 := by
    calc
      _ ≤ left.significand.val * 2 ^ 53 := Nat.mul_le_mul_left _ middle_valid.1.le
      _ < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right left_valid.1 (Nat.two_pow_pos _)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ left.significand.val * middle.significand.val * 2 ^ 53 :=
      Nat.mul_le_mul_left _ right_valid.1.le
    _ < 2 ^ 106 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right pair (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem shift_sum_bound (left middle right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (middle_valid : MagnitudeValid middle)
    (right_valid : MagnitudeValid right) :
    left.shift.val + middle.shift.val + right.shift.val ≤ 6135 := by
  have := left_valid.2
  have := middle_valid.2
  have := right_valid.2
  omega

theorem triple_factorization (left middle right : binary64.Nonnegative) :
    tripleMagnitude left middle right =
      (left.significand.val * middle.significand.val * right.significand.val) *
        2 ^ (left.shift.val + middle.shift.val + right.shift.val) := by
  simp only [tripleMagnitude, scaledMagnitude, pow_add]
  ring

/-- The exact integer numerator of each admitted triple is below `2^6294`. -/
theorem triple_bound (left middle right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (middle_valid : MagnitudeValid middle)
    (right_valid : MagnitudeValid right) : tripleMagnitude left middle right < 2 ^ 6294 := by
  calc
    _ ≤ scaledMagnitude left * scaledMagnitude middle * 2 ^ 2098 :=
      Nat.mul_le_mul_left _ (magnitude_bound right right_valid).le
    _ < 2 ^ 4196 * 2 ^ 2098 := Nat.mul_lt_mul_of_pos_right
      (product_bound left middle left_valid middle_valid) (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

/-- The three binary64 unit denominators multiply to the degree-three denominator. -/
theorem triple_denominator : (2 ^ 1074 : Nat) * 2 ^ 1074 * 2 ^ 1074 = 2 ^ 3222 := by
  rw [← pow_add, ← pow_add]

/-- Exact rational multiplication on the common lattice; this is not rounded
binary64 multiplication. -/
theorem triple_lattice (left middle right : binary64.Nonnegative) :
    ((scaledMagnitude left : ℚ) / 2 ^ 1074) * ((scaledMagnitude middle : ℚ) / 2 ^ 1074) *
      ((scaledMagnitude right : ℚ) / 2 ^ 1074) =
      (tripleMagnitude left middle right : ℚ) / 2 ^ 3222 := by
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [tripleMagnitude, Nat.cast_mul]
  rw [← pow_add, ← pow_add]

/-- A row of at most 17 maximum-size triple terms stays below `2^6299`. -/
theorem row_size_bound : 17 * 2 ^ 6294 < 2 ^ 6299 := by
  calc
    _ < 2 ^ 5 * 2 ^ 6294 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem register99_bits : radix ^ 99 = 2 ^ 6336 := by
  change (2 ^ 64 : Nat) ^ 99 = 2 ^ 6336
  rw [← pow_mul]

theorem row_limit_lt_register99 : (2 ^ 6299 : Nat) < radix ^ 99 := by
  rw [register99_bits]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem row_capacity (count : Nat) (within : count ≤ 17) :
    count * 2 ^ 6294 < 2 ^ 6299 ∧ count * 2 ^ 6294 < radix ^ 99 := by
  have bound := (Nat.mul_le_mul_right _ within).trans_lt row_size_bound
  exact ⟨bound, bound.trans row_limit_lt_register99⟩

/-- Inductive update bound for a row-prefix magnitude total. -/
theorem prefix_update_bound {total term count : Nat}
    (prior : total ≤ count * 2 ^ 6294) (next : term < 2 ^ 6294) :
    total + term < (count + 1) * 2 ^ 6294 := by
  calc
    _ ≤ count * 2 ^ 6294 + term := Nat.add_le_add_right prior _
    _ < count * 2 ^ 6294 + 2 ^ 6294 := Nat.add_lt_add_left next _
    _ = _ := by ring

theorem prefix_update_capacity {total term count : Nat}
    (prior : total ≤ count * 2 ^ 6294) (next : term < 2 ^ 6294) (within : count < 17) :
    total + term < 2 ^ 6299 ∧ total + term < radix ^ 99 := by
  have update := prefix_update_bound prior next
  have capacity := row_capacity (count + 1) (by omega)
  exact ⟨update.trans capacity.1, update.trans capacity.2⟩

/-- Signed row term with two nonnegative factors and one finite signed factor. -/
def tripleSigned (left middle : binary64.Nonnegative) (right : binary64.Finite) : Int :=
  (scaledMagnitude left : Int) * (scaledMagnitude middle : Int) * scaledFinite right

theorem triple_signed_natAbs (left middle : binary64.Nonnegative) (right : binary64.Finite) :
    (tripleSigned left middle right).natAbs = tripleMagnitude left middle right.magnitude := by
  simp only [tripleSigned, tripleMagnitude, Int.natAbs_mul, Int.natAbs_natCast, scaledFinite]
  split <;> simp

theorem triple_signed_bound (left middle : binary64.Nonnegative) (right : binary64.Finite)
    (left_valid : MagnitudeValid left) (middle_valid : MagnitudeValid middle)
    (right_valid : MagnitudeValid right.magnitude) : (tripleSigned left middle right).natAbs < 2 ^ 6294 := by
  rw [triple_signed_natAbs]
  exact triple_bound left middle right.magnitude left_valid middle_valid right_valid

/-- Two ONE factors lift a degree-one numerator to the degree-three lattice. -/
theorem pad_one_linear (value : binary64.Nonnegative) :
    tripleMagnitude one one value = scaledMagnitude value * 2 ^ 2148 := by
  rw [tripleMagnitude, one_magnitude, ← pow_add]
  exact Nat.mul_comm _ _

/-- One ONE factor lifts a degree-two numerator to the degree-three lattice. -/
theorem pad_one_quadratic (left right : binary64.Nonnegative) :
    tripleMagnitude left one right = scaledMagnitude left * scaledMagnitude right * 2 ^ 1074 := by
  rw [tripleMagnitude, one_magnitude]
  ring

theorem pad_one_linear_bound (value : binary64.Nonnegative) (valid : MagnitudeValid value) :
    tripleMagnitude one one value < 2 ^ 6294 := triple_bound one one value one_valid one_valid valid

theorem pad_one_quadratic_bound (left right : binary64.Nonnegative)
    (left_valid : MagnitudeValid left) (right_valid : MagnitudeValid right) :
    tripleMagnitude left one right < 2 ^ 6294 := triple_bound left one right left_valid one_valid right_valid

theorem pad_one_linear_lattice (value : binary64.Nonnegative) :
    (tripleMagnitude one one value : ℚ) / 2 ^ 3222 = (scaledMagnitude value : ℚ) / 2 ^ 1074 := by
  have lattice := triple_lattice one one value
  simp only [one_magnitude, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℚ) ^ 1074 ≠ 0),
    one_mul] at lattice
  exact lattice.symm

theorem pad_one_quadratic_lattice (left right : binary64.Nonnegative) :
    (tripleMagnitude left one right : ℚ) / 2 ^ 3222 =
      ((scaledMagnitude left * scaledMagnitude right : Nat) : ℚ) / 2 ^ 2148 := by
  have lattice := triple_lattice left one right
  simp only [one_magnitude, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity : (2 : ℚ) ^ 1074 ≠ 0), mul_one] at lattice
  rw [div_mul_div_comm, ← pow_add] at lattice
  simpa only [Nat.cast_mul] using lattice.symm

theorem pad_one_linear_signed (value : binary64.Finite) :
    tripleSigned one one value = (2 ^ 2148 : Int) * scaledFinite value := by
  simp only [tripleSigned, one_magnitude, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add]

theorem pad_one_quadratic_signed (left : binary64.Nonnegative) (right : binary64.Finite) :
    tripleSigned left one right = (2 ^ 1074 : Int) * (scaledMagnitude left : Int) * scaledFinite right := by
  simp only [tripleSigned, one_magnitude, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Endpoint parts for the minimum positive subnormal, with exact triple numerator one. -/
def minSubnormalMagnitude : binary64.Nonnegative := ⟨1#u64, 0#usize⟩

theorem min_subnormal_fixture : MagnitudeValid minSubnormalMagnitude ∧
    tripleMagnitude minSubnormalMagnitude minSubnormalMagnitude minSubnormalMagnitude = 1 := by
  constructor
  · constructor <;> decide
  · norm_num [tripleMagnitude, scaledMagnitude, minSubnormalMagnitude]

/-- Endpoint parts for the maximum finite binary64 magnitude. -/
def maxFiniteMagnitude : binary64.Nonnegative := ⟨9007199254740991#u64, 2045#usize⟩

theorem maximum_fixture : MagnitudeValid maxFiniteMagnitude ∧
    17 * tripleMagnitude maxFiniteMagnitude maxFiniteMagnitude maxFiniteMagnitude < 2 ^ 6299 ∧
    17 * tripleMagnitude maxFiniteMagnitude maxFiniteMagnitude maxFiniteMagnitude < radix ^ 99 := by
  have valid : MagnitudeValid maxFiniteMagnitude := by constructor <;> decide
  have term := triple_bound maxFiniteMagnitude maxFiniteMagnitude maxFiniteMagnitude valid valid valid
  have small := (Nat.mul_le_mul_left 17 term.le).trans_lt row_size_bound
  exact ⟨valid, small, small.trans row_limit_lt_register99⟩

end Navier.SourceProofs.Arithmetic.TripleCapacity

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.significand_product_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.significand_product_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.shift_sum_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.shift_sum_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_factorization' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_factorization

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_denominator' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_denominator

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_lattice

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.row_size_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.row_size_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.register99_bits' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.register99_bits

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.row_limit_lt_register99' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.row_limit_lt_register99

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.row_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.row_capacity

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.prefix_update_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.prefix_update_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.prefix_update_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.prefix_update_capacity

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_signed_natAbs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_signed_natAbs

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.triple_signed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.triple_signed_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_lattice

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_lattice

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_linear_signed

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.pad_one_quadratic_signed

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.min_subnormal_fixture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.min_subnormal_fixture

/--
info: 'Navier.SourceProofs.Arithmetic.TripleCapacity.maximum_fixture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleCapacity.maximum_fixture
