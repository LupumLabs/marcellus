/-!
Place-value arithmetic independent of the radix and word representation.
`weight` is the capacity of the prefix below the current digit.
-/

namespace Navier.SourceProofs.Inventory

/-- A larger high digit outweighs every possible lower prefix. -/
theorem prefix_lt_next_digit {low weight digit larger : Nat}
    (bounded : low < weight) (strict : digit < larger) :
    low + digit * weight < larger * weight := by
  calc
    _ < weight + digit * weight := Nat.add_lt_add_right bounded _
    _ = (digit + 1) * weight := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ larger * weight := Nat.mul_le_mul_right weight strict

/-- Compose the prefix and digit equations by cancelling the intermediate
borrow. No ordering or absence of underflow is needed at this stage. -/
theorem extend_subtraction {base weight left right current a b output borrow nextBorrow : Nat}
    (prior : current + right = left + borrow * weight)
    (digit : output + b + borrow = a + nextBorrow * base) :
    (current + output * weight) + (right + b * weight) =
      left + a * weight + nextBorrow * (weight * base) := by
  rw [Nat.add_add_add_comm, prior, ← Nat.add_mul, Nat.add_assoc,
    ← Nat.add_mul, Nat.add_comm borrow, digit, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm base weight, Nat.add_assoc]

theorem finish_subtraction (current larger smaller capacity : Nat) (borrow : Bool)
    (ordered : smaller ≤ larger) (bounded : current < capacity)
    (arithmetic : current + smaller = larger + borrow.toNat * capacity) :
    current = larger - smaller := by
  cases borrow <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul,
    Nat.add_zero] at arithmetic <;> omega

end Navier.SourceProofs.Inventory

/-- info: 'Navier.SourceProofs.Inventory.prefix_lt_next_digit' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.prefix_lt_next_digit

/-- info: 'Navier.SourceProofs.Inventory.extend_subtraction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.extend_subtraction

/-- info: 'Navier.SourceProofs.Inventory.finish_subtraction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.finish_subtraction
