import Aeneas
import Navier.Arithmetic.LimbArithmetic

/-!
Little-endian limb values shared by inventory and register proofs. Prefixes are
interpreted from the words alone, independently of either generated kernel.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.SourceProofs.Inventory

abbrev radix : Nat := 2 ^ 64

def value (words : List Std.U64) : Nat → Nat
  | 0 => 0
  | n + 1 => value words n + words[n]!.val * radix ^ n

theorem value_zero (words : List Std.U64) : value words 0 = 0 := rfl

theorem value_succ (words : List Std.U64) (n : Nat) :
    value words (n + 1) = value words n + words[n]!.val * radix ^ n := rfl

-- Keep concrete limb expansions out of kernel arithmetic.
attribute [irreducible] value

def Ordered (left right : Nat) : Ordering → Prop
  | .lt => left < right
  | .eq => left = right
  | .gt => right < left

theorem value_bound (words : List Std.U64) (n : Nat) : value words n < radix ^ n := by
  induction n with
  | zero => simp [value_zero]
  | succ n ih =>
    have bound : words[n]!.val < radix := (words[n]!).bv.isLt
    rw [value_succ, Nat.pow_succ, Nat.mul_comm (radix ^ n) radix]
    exact prefix_lt_next_digit ih bound

theorem value_lt (left right : List Std.U64) (n : Nat)
    (digit : left[n]!.val < right[n]!.val) :
    value left (n + 1) < value right (n + 1) := by
  rw [value_succ, value_succ]
  exact Nat.lt_of_lt_of_le (prefix_lt_next_digit (value_bound left n) digit) (Nat.le_add_left _ _)

theorem value_equal_digit (left right : List Std.U64) (n : Nat)
    (digit : left[n]!.val = right[n]!.val) (order : Ordering) :
    Ordered (value left (n + 1)) (value right (n + 1)) order ↔
      Ordered (value left n) (value right n) order := by
  cases order <;> simp only [Ordered, value_succ, digit, Nat.add_lt_add_iff_right, Nat.add_left_inj]

theorem value_set_prefix {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (count : Nat)
    (before : count ≤ index.val) :
    value (words.set index replacement).val count = value words.val count := by
  induction count with
  | zero => simp only [value_zero]
  | succ n ih =>
    have unchanged : (words.set index replacement).val[n]! = words.val[n]! := by
      simpa only [Array.getElem!_Nat_eq] using
        Array.getElem!_Nat_set_ne words index n replacement (by omega)
    simp only [value_succ, unchanged, ih (by omega)]

theorem value_set_next {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (bound : index.val < N.val) :
    value (words.set index replacement).val (index.val + 1) =
      value words.val index.val + replacement.val * radix ^ index.val := by
  have changed : (words.set index replacement).val[index.val]! = replacement := by
    simpa only [Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq words index index.val replacement ⟨rfl, by simpa using bound⟩
  simp only [value_succ, value_set_prefix _ _ _ _ (Nat.le_refl _), changed]

/-- Read the digit in the same form used by `value_succ`. -/
theorem read_limb {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (inside : index.val < N.val) :
    Array.index_usize words index = ok words.val[index.val]! := by
  have within : index.val < words.val.length := by simpa using inside
  rw [getElem!_pos words.val index.val within]
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using inside))
  simpa only [same] using called

end Navier.SourceProofs.Inventory

open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem value_zero_iff (words : List Std.U64) (count : Nat) :
    value words count = 0 ↔ ∀ index < count, words[index]!.val = 0 := by
  induction count with
  | zero => simp [value_zero]
  | succ count ih =>
    have positive : radix ^ count ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    rw [value_succ, Nat.add_eq_zero_iff, Nat.mul_eq_zero, or_iff_left positive, ih]
    constructor
    · rintro ⟨before, last⟩ index inside
      by_cases earlier : index < count
      · exact before index earlier
      · have same : index = count := by omega
        simpa [same] using last
    · intro all
      exact ⟨fun index inside => all index (by omega), all count (by omega)⟩

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Inventory.value_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_zero

/-- info: 'Navier.SourceProofs.Inventory.value_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_succ

/-- info: 'Navier.SourceProofs.Inventory.value_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_bound

/-- info: 'Navier.SourceProofs.Inventory.value_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_lt

/-- info: 'Navier.SourceProofs.Inventory.value_equal_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_equal_digit

/-- info: 'Navier.SourceProofs.Inventory.value_set_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_set_prefix

/-- info: 'Navier.SourceProofs.Inventory.value_set_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.value_set_next

/-- info: 'Navier.SourceProofs.Arithmetic.value_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.value_zero_iff
