import Navier.Arithmetic.Register

/-! Modular subtraction retains its final borrow equation. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem subtract_loop_spec {N : Std.Usize} (left right : reference.Register N) :
    reference.Register.subtract_loop left right false 0#usize
      ⦃ returned => ∃ borrow : Bool, denote returned + denote right =
      denote left + borrow.toNat * radix ^ N.val ⦄ := by
  unfold reference.Register.subtract_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => N.val - index.val)
    (inv := fun (current, borrow, index) => index.val ≤ N.val ∧
      value current.limbs.val index.val + value right.limbs.val index.val =
        value left.limbs.val index.val + borrow.toNat * radix ^ index.val ∧
      ∀ j, index.val ≤ j → j < N.val → current.limbs.val[j]!.val = left.limbs.val[j]!.val)
    (post := fun returned => ∃ borrow : Bool, denote returned + denote right =
      denote left + borrow.toNat * radix ^ N.val)
    (body := fun (current, borrow, index) =>
      reference.Register.subtract_loop.body right current borrow index)
    (x := (left, false, 0#usize))
  · intro state invariant
    rcases state with ⟨current, borrow, index⟩
    rcases invariant with ⟨bound, arithmetic, untouched⟩
    dsimp only
    by_cases inside : index.val < N.val
    · have admitted : index < N := by
        simpa using inside
      let a := current.limbs.val[index.val]!
      let b := right.limbs.val[index.val]!
      have read_current : Array.index_usize current.limbs index = ok a :=
        read_limb current.limbs index inside
      have read_right : Array.index_usize right.limbs index = ok b :=
        read_limb right.limbs index inside
      rcases first_eq : core.num.U64.overflowing_sub a b with ⟨difference, carry⟩
      rcases second_eq : core.num.U64.overflowing_sub difference
        (core.convert.num.FromU64Bool.from borrow) with ⟨output, underflow⟩
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec current.limbs index output (by simpa using inside))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq :
          reference.Register.subtract_loop.body right current borrow index =
            ok (ControlFlow.cont (⟨current.limbs.set index output⟩, carry || underflow, next)) := by
        unfold reference.Register.subtract_loop.body
        rw [if_pos admitted, read_current, bind_tc_ok, read_right, bind_tc_ok]
        simp! only [lift, bind_tc_ok, first_eq, second_eq]
        rw [update_eq, bind_tc_ok]
        cases carry <;> simp [advanced]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count]
      apply subtract_step left.limbs right.limbs current.limbs index output borrow
        (carry || underflow) inside arithmetic untouched
      simpa only [first_eq, second_eq] using subtract_digit a b borrow
    · have final_count : index.val = N.val := by omega
      have finished : ¬index < N := by
        simpa using inside
      unfold reference.Register.subtract_loop.body
      rw [if_neg finished]
      simp only [spec_ok]
      rw [final_count] at arithmetic
      exact ⟨borrow, arithmetic⟩
  · simp [value_zero]

theorem subtract_spec {N : Std.Usize} (left right : reference.Register N) :
    reference.Register.subtract left right ⦃ returned =>
      ∃ borrow : Bool, denote returned + denote right =
        denote left + borrow.toNat * radix ^ N.val ⦄ :=
  subtract_loop_spec left right

theorem subtract_exact {N : Std.Usize} (left right : reference.Register N)
    (ordered : denote right ≤ denote left) :
    reference.Register.subtract left right ⦃ result =>
      denote result + denote right = denote left ⦄ := by
  obtain ⟨result, called, borrow, equation⟩ := spec_imp_exists (subtract_spec left right)
  have bound := denote_bound result
  rw [called]
  simp only [spec_ok]
  rw [finish_subtraction _ _ _ _ borrow ordered bound equation, Nat.sub_add_cancel ordered]

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.subtract_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.subtract_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.subtract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.subtract_spec

/-- info: 'Navier.SourceProofs.Arithmetic.subtract_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.subtract_exact
