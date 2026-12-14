import Navier.Semantics.MagnitudeRounding

/-! One rounded product of finite binary64 stored words. -/

namespace Navier.Semantics.FiniteMultiplication

open BinaryEncoding MagnitudeRounding

def Product (left right word : Nat) : Prop :=
  left < 2 ^ 64 ∧ right < 2 ^ 64 ∧ ∃ a b,
    decode .binary64 (left % 2 ^ 63) = some a ∧
    decode .binary64 (right % 2 ^ 63) = some b ∧
    Rounded .binary64 (negativeBit .binary64 left != negativeBit .binary64 right) (a * b) word

theorem rounded {left right word a b : Nat} (product : Product left right word)
    (left_value : decode .binary64 (left % 2 ^ 63) = some a)
    (right_value : decode .binary64 (right % 2 ^ 63) = some b) :
    Rounded .binary64 (negativeBit .binary64 left != negativeBit .binary64 right) (a * b) word := by
  obtain ⟨_, _, x, y, decoded_left, decoded_right, result⟩ := product
  have same_left := Option.some.inj (decoded_left.symm.trans left_value)
  have same_right := Option.some.inj (decoded_right.symm.trans right_value)
  simpa only [same_left, same_right] using result

theorem unique {left right first second : Nat}
    (a : Product left right first) (b : Product left right second) : first = second := by
  obtain ⟨_, _, x, y, left_value, right_value, result⟩ := a
  exact rounded_unique result (rounded b left_value right_value)

theorem commutative {left right word : Nat} (product : Product left right word) :
    Product right left word := by
  obtain ⟨left_bound, right_bound, a, b, left_value, right_value, result⟩ := product
  refine ⟨right_bound, left_bound, b, a, right_value, left_value, ?_⟩
  have signs : (negativeBit .binary64 right != negativeBit .binary64 left) = (negativeBit .binary64 left != negativeBit .binary64 right) := by
    cases negativeBit .binary64 left <;> cases negativeBit .binary64 right <;> rfl
  simpa only [signs, Nat.mul_comm] using result

theorem range {left right word : Nat} (product : Product left right word) :
    word % 2 ^ 63 ≤ Format.infinity .binary64 := by
  obtain ⟨_, _, a, b, _, _, result⟩ := product
  exact rounded_range result

theorem nearest {left right word a b output other other_output : Nat}
    (product : Product left right word)
    (left_value : decode .binary64 (left % 2 ^ 63) = some a)
    (right_value : decode .binary64 (right % 2 ^ 63) = some b)
    (finite : decode .binary64 (word % 2 ^ 63) = some output)
    (other_finite : decode .binary64 other = some other_output) :
    Nat.dist (a * b) (output * 2 ^ 1074) ≤ Nat.dist (a * b) (other_output * 2 ^ 1074) := by
  simpa only [minimumShift] using
    finite_nearest_word (rounded product left_value right_value) finite other_finite

theorem overflow_iff {left right word a b : Nat} (product : Product left right word)
    (left_value : decode .binary64 (left % 2 ^ 63) = some a)
    (right_value : decode .binary64 (right % 2 ^ 63) = some b) :
    word % 2 ^ 63 = Format.infinity .binary64 ↔ OverflowMagnitude .binary64 (a * b) :=
  rounded_overflow_iff (rounded product left_value right_value)

end Navier.Semantics.FiniteMultiplication

/-- info: 'Navier.Semantics.FiniteMultiplication.Product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.Product

/-- info: 'Navier.Semantics.FiniteMultiplication.rounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.rounded

/-- info: 'Navier.Semantics.FiniteMultiplication.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.unique

/-- info: 'Navier.Semantics.FiniteMultiplication.commutative' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.commutative

/-- info: 'Navier.Semantics.FiniteMultiplication.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.range

/-- info: 'Navier.Semantics.FiniteMultiplication.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.nearest

/-- info: 'Navier.Semantics.FiniteMultiplication.overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteMultiplication.overflow_iff
