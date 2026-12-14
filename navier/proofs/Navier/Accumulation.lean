/- Exact carry propagation and returned buffers for production INV1.

   Word decoding and the full checker remain separate obligations.
-/
import Navier.Inventory

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Accumulation

theorem value_set_weight {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (count : Nat)
    (inside : index.val < count) (bound : count ≤ N.val) :
    value (words.set index replacement).val count +
        words.val[index.val]!.val * radix ^ index.val =
      value words.val count + replacement.val * radix ^ index.val := by
  induction count with
  | zero => omega
  | succ n ih =>
    by_cases last : index.val = n
    · subst n
      rw [value_set_next _ _ _ (by omega), value_succ]
      omega
    · have earlier : index.val < n := by omega
      have unchanged : (words.set index replacement).val[n]! = words.val[n]! := by
        simpa only [Array.getElem!_Nat_eq] using
          Array.getElem!_Nat_set_ne words index n replacement (by omega)
      have equation := ih earlier (by omega)
      simp only [value_succ, unchanged]
      omega

theorem add_digit (a b : Std.U64) :
    let result := core.num.U64.overflowing_add a b
    result.1.val + result.2.toNat * radix = a.val + b.val := by
  have specification := core.num.U64.overflowing_add_eq a b
  simp only [UScalar.size_UScalarTyU64, U64.size, U64.numBits] at specification
  split_ifs at specification <;> obtain ⟨sum, carry⟩ := specification <;>
    simp only [carry, Bool.toNat_true, Bool.toNat_false, zero_mul, one_mul, Nat.add_zero] <;>
    exact sum

theorem set_opt_none {α : Type} (words : List α) (index : Nat) :
    words.set_opt index none = words := by
  induction words generalizing index with
  | nil => rfl
  | cons a tail ih =>
    cases index <;> simp [List.set_opt, ih]

theorem set_opt_some {α : Type} (words : List α) (index : Nat) (replacement : α) :
    words.set_opt index (some replacement) = words.set index replacement := by
  induction words generalizing index with
  | nil => rfl
  | cons a tail ih =>
    cases index <;> simp [List.set_opt, ih]

theorem restore_none {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize) :
    Array.from_slice words (words.to_slice.set_opt index none) = words := by
  apply Subtype.ext
  simp [Slice.set_opt, Array.from_slice, Array.to_slice, set_opt_none]

theorem restore_some {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) :
    Array.from_slice words (words.to_slice.set_opt index (some replacement)) =
      words.set index replacement := by
  apply Subtype.ext
  simp [Slice.set_opt, Array.from_slice, Array.to_slice, set_opt_some]

theorem get_mut {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words.to_slice index =
      ok (words.val[index.val]?, words.to_slice.set_opt index) := rfl

theorem add_body_zero (words : NavierSource.inventory.ScaledInventory) (index : Std.Usize) :
    NavierSource.inventory.ScaledInventory.add_limb_loop.body words index 0#u64 =
      ok (.done (.Ok (), words)) := by
  simp [NavierSource.inventory.ScaledInventory.add_limb_loop.body]

theorem add_body_outside (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64) (nonzero : input ≠ 0#u64)
    (outside : 33 ≤ index.val) :
    NavierSource.inventory.ScaledInventory.add_limb_loop.body words index input =
      ok (.done (.Err .Capacity, words)) := by
  have absent : words.val[index.val]? = none := by
    exact List.getElem?_eq_none (by simpa using outside)
  have flag : (input != 0#u64) = true := by simp [nonzero]
  simp! only [NavierSource.inventory.ScaledInventory.add_limb_loop.body,
    flag, ↓reduceIte, Array.to_slice_mut, lift, bind_tc_ok,
    get_mut, absent, restore_none]

theorem add_body_inside (words : NavierSource.inventory.ScaledInventory)
    (index next : Std.Usize) (input : Std.U64) (sum : Std.U64) (carry : Bool)
    (nonzero : input ≠ 0#u64) (inside : index.val < 33)
    (digit : core.num.U64.overflowing_add words.val[index.val]! input = (sum, carry))
    (advance : index + 1#usize = ok next) :
    NavierSource.inventory.ScaledInventory.add_limb_loop.body words index input =
      ok (.cont (words.set index sum, next, core.convert.num.FromU64Bool.from carry)) := by
  have present : words.val[index.val]? = some words.val[index.val]! := by
    have h : index.val < words.val.length := by simpa using inside
    simp only [List.getElem?_eq_getElem h, getElem!_pos words.val index.val h]
  have flag : (input != 0#u64) = true := by simp [nonzero]
  simp! only [NavierSource.inventory.ScaledInventory.add_limb_loop.body,
    flag, ↓reduceIte, Array.to_slice_mut, lift, bind_tc_ok,
    get_mut, present, digit, advance, restore_some]

def Added (total : Nat)
    (returned : core.result.Result Unit NavierSource.inventory.InventoryError ×
      NavierSource.inventory.ScaledInventory) : Prop :=
  value returned.2.val 33 = total % radix ^ 33 ∧
    returned.1 = if total < radix ^ 33 then .Ok () else .Err .Capacity

theorem finish_capacity (current amount power capacity : Nat)
    (bounded : current < capacity) (nonzero : 0 < amount) (positive : 0 < power)
    (multiple : capacity ∣ power) :
    (current + amount * power) % capacity = current ∧
      ¬current + amount * power < capacity := by
  have large : capacity ≤ power := Nat.le_of_dvd positive multiple
  constructor
  · simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd multiple,
      Nat.mod_eq_of_lt bounded]
  · nlinarith

theorem add_limb_loop_spec (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64) :
    NavierSource.inventory.ScaledInventory.add_limb_loop words index input
      ⦃ returned => Added (value words.val 33 + input.val * radix ^ index.val) returned ⦄ := by
  let total := value words.val 33 + input.val * radix ^ index.val
  unfold NavierSource.inventory.ScaledInventory.add_limb_loop
  apply loop.spec_decr_nat
    (measure := fun (_, position, _) => 33 - position.val)
    (inv := fun (current, position, pending) =>
      value current.val 33 + pending.val * radix ^ position.val = total)
    (post := Added total)
    (body := fun (current, position, pending) =>
      NavierSource.inventory.ScaledInventory.add_limb_loop.body current position pending)
    (x := (words, index, input))
  · intro state invariant
    rcases state with ⟨current, position, pending⟩
    dsimp only
    by_cases zero : pending = 0#u64
    · subst pending
      rw [add_body_zero]
      simp only [spec_ok, Added]
      have exact_value : value current.val 33 = total := by simpa using invariant
      rw [← exact_value, Nat.mod_eq_of_lt (value_bound current.val 33),
        if_pos (value_bound current.val 33)]
      exact ⟨rfl, rfl⟩
    · by_cases inside : position.val < 33
      · obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = position.val + 1 := by scalar_tac
        rcases digit : core.num.U64.overflowing_add current.val[position.val]! pending with
          ⟨sum, carry⟩
        rw [add_body_inside current position next pending sum carry zero inside digit advanced]
        simp only [spec_ok]
        refine ⟨?_, by omega⟩
        have from_nat : (core.convert.num.FromU64Bool.from carry).val = carry.toNat := by
          cases carry <;> simp [core.convert.num.FromU64Bool.from]
        have updated := value_set_weight current position sum 33 inside (by simp)
        have digit_value : sum.val + carry.toNat * radix =
            current.val[position.val]!.val + pending.val := by
          simpa only [digit] using add_digit current.val[position.val]! pending
        have scaled := congrArg (fun n => n * radix ^ position.val) digit_value
        rw [from_nat, next_count, pow_succ]
        nlinarith only [invariant, updated, scaled]
      · rw [add_body_outside current position pending zero (by omega)]
        simp only [spec_ok, Added]
        have nonzero : 0 < pending.val := by scalar_tac
        have facts := finish_capacity (value current.val 33) pending.val
          (radix ^ position.val) (radix ^ 33) (value_bound current.val 33) nonzero
          (Nat.pow_pos (by decide)) (Nat.pow_dvd_pow radix (by omega))
        rw [← invariant, if_neg facts.2]
        exact ⟨facts.1.symm, rfl⟩
  · rfl

theorem add_limb_spec (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64) :
    NavierSource.inventory.ScaledInventory.add_limb words index input
      ⦃ returned => Added (value words.val 33 + input.val * radix ^ index.val) returned ⦄ :=
  add_limb_loop_spec words index input

theorem add_limb_ordinary (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_limb words index input = ok returned ∧
      Added (value words.val 33 + input.val * radix ^ index.val) returned :=
  spec_imp_exists (add_limb_spec words index input)

theorem add_limb_bounded (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64)
    (capacity : value words.val 33 + input.val * radix ^ index.val < radix ^ 33) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_limb words index input =
        ok (.Ok (), returned) ∧
      value returned.val 33 = value words.val 33 + input.val * radix ^ index.val := by
  obtain ⟨⟨result, returned⟩, actual, arithmetic, outcome⟩ := add_limb_ordinary words index input
  simp only [if_pos capacity] at outcome
  subst result
  exact ⟨returned, actual, by simpa only [Nat.mod_eq_of_lt capacity] using arithmetic⟩

theorem add_limb_capacity (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64)
    (capacity : radix ^ 33 ≤ value words.val 33 + input.val * radix ^ index.val) :
    ∃ returned, NavierSource.inventory.ScaledInventory.add_limb words index input =
        ok (.Err .Capacity, returned) ∧
      value returned.val 33 = (value words.val 33 + input.val * radix ^ index.val) % radix ^ 33 := by
  obtain ⟨⟨result, returned⟩, actual, arithmetic, outcome⟩ := add_limb_ordinary words index input
  simp only [if_neg (by omega : ¬value words.val 33 + input.val * radix ^ index.val < radix ^ 33)]
    at outcome
  subst result
  exact ⟨returned, actual, arithmetic⟩

theorem add_limb_zero (words : NavierSource.inventory.ScaledInventory) (index : Std.Usize) :
    NavierSource.inventory.ScaledInventory.add_limb words index 0#u64 = ok (.Ok (), words) := by
  unfold NavierSource.inventory.ScaledInventory.add_limb
    NavierSource.inventory.ScaledInventory.add_limb_loop
  rw [loop]
  simp only [add_body_zero]

theorem add_limb_outside (words : NavierSource.inventory.ScaledInventory)
    (index : Std.Usize) (input : Std.U64) (nonzero : input ≠ 0#u64)
    (outside : 33 ≤ index.val) :
    NavierSource.inventory.ScaledInventory.add_limb words index input =
      ok (.Err .Capacity, words) := by
  unfold NavierSource.inventory.ScaledInventory.add_limb
    NavierSource.inventory.ScaledInventory.add_limb_loop
  rw [loop]
  simp only [add_body_outside words index input nonzero outside]

end Navier.SourceProofs.Accumulation

/-- info: 'Navier.SourceProofs.Accumulation.value_set_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.value_set_weight

/-- info: 'Navier.SourceProofs.Accumulation.add_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_digit

/-- info: 'Navier.SourceProofs.Accumulation.set_opt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.set_opt_none

/-- info: 'Navier.SourceProofs.Accumulation.set_opt_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.set_opt_some

/-- info: 'Navier.SourceProofs.Accumulation.restore_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.restore_none

/-- info: 'Navier.SourceProofs.Accumulation.restore_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.restore_some

/-- info: 'Navier.SourceProofs.Accumulation.get_mut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.get_mut

/-- info: 'Navier.SourceProofs.Accumulation.add_body_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_body_zero

/-- info: 'Navier.SourceProofs.Accumulation.add_body_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_body_outside

/-- info: 'Navier.SourceProofs.Accumulation.add_body_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_body_inside

/-- info: 'Navier.SourceProofs.Accumulation.finish_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.finish_capacity

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_loop_spec

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_spec

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_ordinary

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_bounded

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_capacity

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_zero

/-- info: 'Navier.SourceProofs.Accumulation.add_limb_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Accumulation.add_limb_outside
