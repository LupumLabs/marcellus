/- Exact limb ordering and absolute difference for production INV1.

   These generated-model laws exclude decoding, accumulation, tolerance policy
   and the live floating-point adapter.
-/
import Navier.Source.Funs
import Mathlib.Data.Nat.Dist
import Navier.Arithmetic.LimbOperations

open Aeneas Aeneas.Std Result WP

namespace Navier.SourceProofs.Inventory

theorem compare_loop_spec {N : Std.Usize} (left right : Array Std.U64 N)
    (index : Std.Usize) (bound : index.val ≤ N.val) :
    NavierSource.inventory.compare_loop left right index ⦃ order =>
      Ordered (value left.val index.val) (value right.val index.val) order ⦄ :=
  compare_limbs_spec left right index bound

theorem compare_spec {N : Std.Usize} (left right : Array Std.U64 N) :
    NavierSource.inventory.compare left right ⦃ order =>
      Ordered (value left.val N.val) (value right.val N.val) order ⦄ :=
  compare_loop_spec left right N (Nat.le_refl _)

theorem difference_loop_spec (larger smaller : Array Std.U64 33#usize)
    (ordered : value smaller.val 33 ≤ value larger.val 33) :
    NavierSource.inventory.ScaledInventory.difference_loop larger smaller false 0#usize
      ⦃ returned => value returned.val 33 = value larger.val 33 - value smaller.val 33 ⦄ := by
  unfold NavierSource.inventory.ScaledInventory.difference_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => 33 - index.val)
    (inv := fun (current, borrow, index) => index.val ≤ 33 ∧
      value current.val index.val + value smaller.val index.val =
        value larger.val index.val + borrow.toNat * radix ^ index.val ∧
      ∀ j, index.val ≤ j → j < 33 → current.val[j]!.val = larger.val[j]!.val)
    (post := fun returned => value returned.val 33 = value larger.val 33 - value smaller.val 33)
    (body := fun (current, borrow, index) =>
      NavierSource.inventory.ScaledInventory.difference_loop.body smaller current borrow index)
    (x := (larger, false, 0#usize))
  · intro state invariant
    rcases state with ⟨current, borrow, index⟩
    rcases invariant with ⟨bound, arithmetic, untouched⟩
    dsimp only
    by_cases inside : index.val < 33
    · have admitted : index < NavierSource.inventory.SUM_LIMBS := by
        simpa [NavierSource.inventory.SUM_LIMBS] using inside
      let a := current.val[index.val]!
      let b := smaller.val[index.val]!
      have read_current : Array.index_usize current index = ok a :=
        read_limb current index inside
      have read_smaller : Array.index_usize smaller index = ok b :=
        read_limb smaller index inside
      rcases first_eq : core.num.U64.overflowing_sub a b with ⟨difference, carry⟩
      rcases second_eq : core.num.U64.overflowing_sub difference
        (core.convert.num.FromU64Bool.from borrow) with ⟨output, underflow⟩
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec current index output (by simpa using inside))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq :
          NavierSource.inventory.ScaledInventory.difference_loop.body smaller current borrow index =
            ok (ControlFlow.cont (current.set index output, carry || underflow, next)) := by
        unfold NavierSource.inventory.ScaledInventory.difference_loop.body
        rw [if_pos admitted, read_current, bind_tc_ok, read_smaller, bind_tc_ok]
        simp! only [lift, bind_tc_ok, first_eq, second_eq]
        rw [update_eq, bind_tc_ok]
        cases carry <;> simp [advanced]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count]
      apply subtract_step larger smaller current index output borrow
        (carry || underflow) inside arithmetic untouched
      simpa only [first_eq, second_eq] using subtract_digit a b borrow
    · have final_count : index.val = 33 := by omega
      have finished : ¬index < NavierSource.inventory.SUM_LIMBS := by
        simpa [NavierSource.inventory.SUM_LIMBS] using inside
      unfold NavierSource.inventory.ScaledInventory.difference_loop.body
      rw [if_neg finished]
      simp only [spec_ok]
      rw [final_count] at arithmetic
      exact finish_subtraction _ _ _ _ borrow ordered (value_bound current.val 33) arithmetic
  · simp [value_zero]

theorem difference_spec (left right : NavierSource.inventory.ScaledInventory) :
    NavierSource.inventory.ScaledInventory.difference left right ⦃ returned =>
      value returned.val 33 = Nat.dist (value left.val 33) (value right.val 33) ⦄ := by
  unfold NavierSource.inventory.ScaledInventory.difference
  obtain ⟨order, compared, order_spec⟩ := spec_imp_exists (compare_spec left right)
  have width : (33#usize : Std.Usize).val = 33 := by simp
  simp only [width] at order_spec
  rw [compared, bind_tc_ok]
  cases order <;> simp only [Ordered] at order_spec
  · obtain ⟨returned, called, exact_value⟩ := spec_imp_exists
      (difference_loop_spec right left (Nat.le_of_lt order_spec))
    simp! only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, called, spec_ok]
    rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt order_spec)]
    exact exact_value
  · obtain ⟨returned, called, exact_value⟩ := spec_imp_exists
      (difference_loop_spec left right (Nat.le_of_eq order_spec.symm))
    simp! only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, called, spec_ok]
    rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_eq order_spec.symm)]
    exact exact_value
  · obtain ⟨returned, called, exact_value⟩ := spec_imp_exists
      (difference_loop_spec left right (Nat.le_of_lt order_spec))
    simp! only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, called, spec_ok]
    rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt order_spec)]
    exact exact_value

theorem difference_ordinary (left right : NavierSource.inventory.ScaledInventory) :
    ∃ returned, NavierSource.inventory.ScaledInventory.difference left right = ok returned ∧
      value returned.val 33 = Nat.dist (value left.val 33) (value right.val 33) :=
  spec_imp_exists (difference_spec left right)

theorem difference_zero_iff (left right returned : NavierSource.inventory.ScaledInventory)
    (actual : NavierSource.inventory.ScaledInventory.difference left right = ok returned) :
    value returned.val 33 = 0 ↔ value left.val 33 = value right.val 33 := by
  obtain ⟨result, called, exact_value⟩ := difference_ordinary left right
  have same : result = returned := by rw [actual] at called; cases called; rfl
  subst result
  rw [exact_value]
  exact ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩

end Navier.SourceProofs.Inventory

/-- info: 'Navier.SourceProofs.Inventory.compare_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.compare_loop_spec

/-- info: 'Navier.SourceProofs.Inventory.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.compare_spec

/-- info: 'Navier.SourceProofs.Inventory.difference_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.difference_loop_spec

/-- info: 'Navier.SourceProofs.Inventory.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.difference_spec

/-- info: 'Navier.SourceProofs.Inventory.difference_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.difference_ordinary

/-- info: 'Navier.SourceProofs.Inventory.difference_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.difference_zero_iff
