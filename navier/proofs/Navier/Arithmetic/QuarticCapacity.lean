import Navier.Arithmetic.TripleCapacity

/-! Concrete capacity for 46 integer-weighted quartic rows and counted squares.
These numerical lemmas do not assert source-call exactness or owner coverage. -/

open Aeneas Aeneas.Std NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.TripleCapacity

namespace Navier.SourceProofs.Arithmetic.QuarticCapacity

set_option autoImplicit false
set_option exponentiation.threshold 20000

def quarticMagnitude (first second third fourth : binary64.Nonnegative) : Nat :=
  scaledMagnitude first * scaledMagnitude second * scaledMagnitude third * scaledMagnitude fourth

theorem quartic_bound (first second third fourth : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (second_valid : MagnitudeValid second)
    (third_valid : MagnitudeValid third) (fourth_valid : MagnitudeValid fourth) :
    quarticMagnitude first second third fourth < 2 ^ 8392 := by
  have triple := triple_bound first second third first_valid second_valid third_valid
  calc
    _ ≤ tripleMagnitude first second third * 2 ^ 2098 :=
      Nat.mul_le_mul_left _ (magnitude_bound fourth fourth_valid).le
    _ < 2 ^ 6294 * 2 ^ 2098 := Nat.mul_lt_mul_of_pos_right triple (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem weighted_bound (first second third fourth : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (second_valid : MagnitudeValid second)
    (third_valid : MagnitudeValid third) (fourth_valid : MagnitudeValid fourth)
    (coefficient : Nat) (coefficient_bound : coefficient ≤ 2 ^ 15) :
    coefficient * quarticMagnitude first second third fourth < 2 ^ 8407 := by
  calc
    _ ≤ 2 ^ 15 * quarticMagnitude first second third fourth :=
      Nat.mul_le_mul_right _ coefficient_bound
    _ < 2 ^ 15 * 2 ^ 8392 :=
      Nat.mul_lt_mul_of_pos_left
        (quartic_bound first second third fourth first_valid second_valid third_valid fourth_valid)
        (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem shift_sum_bound (first second third fourth : binary64.Nonnegative)
    (first_valid : MagnitudeValid first) (second_valid : MagnitudeValid second)
    (third_valid : MagnitudeValid third) (fourth_valid : MagnitudeValid fourth) :
    first.shift.val + second.shift.val + third.shift.val + fourth.shift.val ≤ 8180 := by
  have := first_valid.2
  have := second_valid.2
  have := third_valid.2
  have := fourth_valid.2
  omega

theorem quartic_factorization (first second third fourth : binary64.Nonnegative) :
    quarticMagnitude first second third fourth =
      (first.significand.val * second.significand.val * third.significand.val * fourth.significand.val) *
        2 ^ (first.shift.val + second.shift.val + third.shift.val + fourth.shift.val) := by
  simp only [quarticMagnitude, scaledMagnitude, pow_add]
  ring

theorem quartic_lattice (first second third fourth : binary64.Nonnegative) :
    ((scaledMagnitude first : ℚ) / 2 ^ 1074) * ((scaledMagnitude second : ℚ) / 2 ^ 1074) *
      ((scaledMagnitude third : ℚ) / 2 ^ 1074) * ((scaledMagnitude fourth : ℚ) / 2 ^ 1074) =
      (quarticMagnitude first second third fourth : ℚ) / 2 ^ 4296 := by
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  simp only [quarticMagnitude, Nat.cast_mul]
  rw [← pow_add, ← pow_add, ← pow_add]

theorem row_size_bound : 46 * 2 ^ 8407 < 2 ^ 8413 := by
  calc
    _ < 2 ^ 6 * 2 ^ 8407 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem register132_bits : radix ^ 132 = 2 ^ 8448 := by
  change (2 ^ 64 : Nat) ^ 132 = 2 ^ 8448
  rw [← pow_mul]

theorem row_limit_lt_register132 : (2 ^ 8413 : Nat) < radix ^ 132 := by
  rw [register132_bits]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem row_capacity (count : Nat) (within : count ≤ 46) :
    count * 2 ^ 8407 < 2 ^ 8413 ∧ count * 2 ^ 8407 < radix ^ 132 := by
  have bound := (Nat.mul_le_mul_right _ within).trans_lt row_size_bound
  exact ⟨bound, bound.trans row_limit_lt_register132⟩

theorem prefix_update_bound {total term count : Nat}
    (prior : total ≤ count * 2 ^ 8407) (next : term < 2 ^ 8407) :
    total + term < (count + 1) * 2 ^ 8407 := by
  calc
    _ ≤ count * 2 ^ 8407 + term := Nat.add_le_add_right prior _
    _ < count * 2 ^ 8407 + 2 ^ 8407 := Nat.add_lt_add_left next _
    _ = _ := by ring

theorem prefix_update_capacity {total term count : Nat}
    (prior : total ≤ count * 2 ^ 8407) (next : term < 2 ^ 8407) (within : count < 46) :
    total + term < 2 ^ 8413 ∧ total + term < radix ^ 132 := by
  have update := prefix_update_bound prior next
  have capacity := row_capacity (count + 1) (by omega)
  exact ⟨update.trans capacity.1, update.trans capacity.2⟩

theorem square_bound (number : Nat) (bounded : number < 2 ^ 8413) :
    number ^ 2 < 2 ^ 16826 := by
  rw [pow_two]
  calc
    _ ≤ number * 2 ^ 8413 := Nat.mul_le_mul_left _ bounded.le
    _ < 2 ^ 8413 * 2 ^ 8413 := Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem register264_bits : radix ^ 264 = 2 ^ 16896 := by
  change (2 ^ 64 : Nat) ^ 264 = 2 ^ 16896
  rw [← pow_mul]

theorem counted_bound (count : Std.U64) : count.val * 2 ^ 16826 < 2 ^ 16890 := by
  have bounded : count.val < 2 ^ 64 := count.bv.isLt
  calc
    _ < 2 ^ 64 * 2 ^ 16826 := Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add]

theorem counted_capacity (count : Std.U64) : count.val * 2 ^ 16826 < radix ^ 264 := by
  apply (counted_bound count).trans
  rw [register264_bits]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem square_prefix_update {total square count : Nat}
    (prior : total ≤ count * 2 ^ 16826) (next : square < 2 ^ 16826) :
    total + square < (count + 1) * 2 ^ 16826 := by
  calc
    _ < count * 2 ^ 16826 + 2 ^ 16826 := Nat.add_lt_add_of_le_of_lt prior next
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]

theorem square_prefix_capacity (count limit : Std.U64) (total square : Nat)
    (within : count.val < limit.val) (prior : total ≤ count.val * 2 ^ 16826)
    (next : square < 2 ^ 16826) : total + square < radix ^ 264 := by
  have updated := square_prefix_update prior next
  have remaining : count.val + 1 ≤ limit.val := by omega
  exact (updated.trans_le (Nat.mul_le_mul_right _ remaining)).trans (counted_capacity limit)

end Navier.SourceProofs.Arithmetic.QuarticCapacity
