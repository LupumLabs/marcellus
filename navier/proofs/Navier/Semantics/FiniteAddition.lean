import Navier.Semantics.MagnitudeRounding
import Mathlib.Data.Int.NatAbs

/-! Signed finite addition and subtraction, with one rounding per operation. -/

namespace Navier.Semantics.FiniteAddition

open BinaryEncoding MagnitudeRounding

inductive Operation where
  | add
  | subtract
  deriving DecidableEq

def rightNegative : Operation → Bool → Bool
  | .add, sign => sign
  | .subtract, sign => !sign

def signed (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

def exactSum (left_negative right_negative : Bool) (a b : Nat) : Int :=
  signed left_negative a + signed right_negative b

def resultNegative (left_negative right_negative : Bool) (sum : Int) : Bool :=
  if sum = 0 then left_negative && right_negative else decide (sum < 0)

def RoundedSum (left_negative right_negative : Bool) (a b word : Nat) : Prop :=
  let sum := exactSum left_negative right_negative a b
  Rounded .binary64 (resultNegative left_negative right_negative sum) (sum.natAbs * 2 ^ 1074) word

def Evaluates (operation : Operation) (left right word : Nat) : Prop :=
  left < 2 ^ 64 ∧ right < 2 ^ 64 ∧ ∃ a b,
    decode .binary64 (left % 2 ^ 63) = some a ∧
    decode .binary64 (right % 2 ^ 63) = some b ∧
    RoundedSum (negativeBit .binary64 left) (rightNegative operation (negativeBit .binary64 right)) a b word

theorem same_sign (negative : Bool) (a b : Nat) :
    (exactSum negative negative a b).natAbs = a + b ∧
      resultNegative negative negative (exactSum negative negative a b) = negative := by
  have equation : exactSum negative negative a b = signed negative (a + b) := by
    cases negative <;> simp [exactSum, signed]
    omega
  rw [equation]
  cases negative <;>
    simp only [signed, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
      resultNegative, Bool.false_and, Bool.true_and, true_and]
  all_goals split_ifs <;> simp_all
  all_goals omega


theorem cancellation (left_negative right_negative : Bool) (different : left_negative ≠ right_negative)
    (a : Nat) : exactSum left_negative right_negative a a = 0 ∧
      resultNegative left_negative right_negative 0 = false := by
  cases left_negative <;> cases right_negative <;> simp_all [exactSum, signed, resultNegative]

theorem left_larger (left_negative right_negative : Bool) (different : left_negative ≠ right_negative)
    {a b : Nat} (larger : b < a) :
    (exactSum left_negative right_negative a b).natAbs = a - b ∧
      resultNegative left_negative right_negative (exactSum left_negative right_negative a b) = left_negative := by
  cases left_negative <;> cases right_negative <;> simp_all [exactSum, signed, resultNegative]
  all_goals omega

theorem right_larger (left_negative right_negative : Bool) (different : left_negative ≠ right_negative)
    {a b : Nat} (larger : a < b) :
    (exactSum left_negative right_negative a b).natAbs = b - a ∧
      resultNegative left_negative right_negative (exactSum left_negative right_negative a b) = right_negative := by
  have swapped := left_larger right_negative left_negative (Ne.symm different) larger
  have sum : exactSum right_negative left_negative b a = exactSum left_negative right_negative a b := by
    simp only [exactSum, Int.add_comm]
  have signs : resultNegative right_negative left_negative (exactSum left_negative right_negative a b) =
      resultNegative left_negative right_negative (exactSum left_negative right_negative a b) := by
    simp only [resultNegative, Bool.and_comm]
  simpa only [sum, signs] using swapped

theorem rounded {operation : Operation} {left right word a b : Nat}
    (result : Evaluates operation left right word)
    (left_value : decode .binary64 (left % 2 ^ 63) = some a)
    (right_value : decode .binary64 (right % 2 ^ 63) = some b) :
    RoundedSum (negativeBit .binary64 left) (rightNegative operation (negativeBit .binary64 right)) a b word := by
  obtain ⟨_, _, x, y, decoded_left, decoded_right, rounded⟩ := result
  have same_left := Option.some.inj (decoded_left.symm.trans left_value)
  have same_right := Option.some.inj (decoded_right.symm.trans right_value)
  simpa only [same_left, same_right] using rounded

theorem unique {operation : Operation} {left right first second : Nat}
    (a : Evaluates operation left right first) (b : Evaluates operation left right second) : first = second := by
  obtain ⟨_, _, x, y, left_value, right_value, result⟩ := a
  exact rounded_unique result (rounded b left_value right_value)

theorem add_commutative {left right word : Nat} (result : Evaluates .add left right word) :
    Evaluates .add right left word := by
  obtain ⟨left_bound, right_bound, a, b, left_value, right_value, rounded⟩ := result
  refine ⟨right_bound, left_bound, b, a, right_value, left_value, ?_⟩
  have sum : exactSum (negativeBit .binary64 right) (negativeBit .binary64 left) b a =
      exactSum (negativeBit .binary64 left) (negativeBit .binary64 right) a b := by
    simp only [exactSum, Int.add_comm]
  change Rounded .binary64 _ _ _
  change Rounded .binary64 _ _ _ at rounded
  simp only [rightNegative] at rounded ⊢
  rw [sum]
  have signs : resultNegative (negativeBit .binary64 right) (negativeBit .binary64 left)
      (exactSum (negativeBit .binary64 left) (negativeBit .binary64 right) a b) =
      resultNegative (negativeBit .binary64 left) (negativeBit .binary64 right)
        (exactSum (negativeBit .binary64 left) (negativeBit .binary64 right) a b) := by
    simp only [resultNegative, Bool.and_comm]
  rw [signs]
  exact rounded

theorem range {operation : Operation} {left right word : Nat} (result : Evaluates operation left right word) :
    word % 2 ^ 63 ≤ Format.infinity .binary64 := by
  obtain ⟨_, _, a, b, _, _, rounded⟩ := result
  exact rounded_range rounded

theorem nearest {left_negative right_negative : Bool} {a b word output other other_output : Nat}
    (result : RoundedSum left_negative right_negative a b word)
    (finite : decode .binary64 (word % 2 ^ 63) = some output)
    (other_finite : decode .binary64 other = some other_output) :
    Nat.dist ((exactSum left_negative right_negative a b).natAbs * 2 ^ 1074) (output * 2 ^ 1074) ≤
      Nat.dist ((exactSum left_negative right_negative a b).natAbs * 2 ^ 1074) (other_output * 2 ^ 1074) := by
  simpa only [minimumShift] using finite_nearest_word result finite other_finite

theorem overflow_iff {left_negative right_negative : Bool} {a b word : Nat}
    (result : RoundedSum left_negative right_negative a b word) :
    word % 2 ^ 63 = Format.infinity .binary64 ↔
      OverflowMagnitude .binary64 ((exactSum left_negative right_negative a b).natAbs * 2 ^ 1074) :=
  rounded_overflow_iff result

end Navier.Semantics.FiniteAddition

/-- info: 'Navier.Semantics.FiniteAddition.rightNegative' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.rightNegative

/-- info: 'Navier.Semantics.FiniteAddition.signed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.signed

/-- info: 'Navier.Semantics.FiniteAddition.exactSum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.exactSum

/-- info: 'Navier.Semantics.FiniteAddition.resultNegative' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.resultNegative

/-- info: 'Navier.Semantics.FiniteAddition.RoundedSum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.RoundedSum

/-- info: 'Navier.Semantics.FiniteAddition.Evaluates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.Evaluates

/-- info: 'Navier.Semantics.FiniteAddition.same_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.same_sign

/-- info: 'Navier.Semantics.FiniteAddition.cancellation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.cancellation

/-- info: 'Navier.Semantics.FiniteAddition.left_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.left_larger

/-- info: 'Navier.Semantics.FiniteAddition.right_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.right_larger

/-- info: 'Navier.Semantics.FiniteAddition.rounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.rounded

/-- info: 'Navier.Semantics.FiniteAddition.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.unique

/-- info: 'Navier.Semantics.FiniteAddition.add_commutative' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.add_commutative

/-- info: 'Navier.Semantics.FiniteAddition.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.range

/-- info: 'Navier.Semantics.FiniteAddition.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.nearest

/-- info: 'Navier.Semantics.FiniteAddition.overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FiniteAddition.overflow_iff
