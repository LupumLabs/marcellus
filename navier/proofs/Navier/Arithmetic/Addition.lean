import Navier.Arithmetic.Register
import Navier.Accumulation

/-! Register addition retains the complete sum through its low limbs and carry. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic

theorem add_carry_digit (a b : Std.U64) (carry : Bool) :
    let first := core.num.U64.overflowing_add a b
    let second := core.num.U64.overflowing_add first.1
      (core.convert.num.FromU64Bool.from carry)
    second.1.val + (first.2 || second.2).toNat * radix = a.val + b.val + carry.toNat := by
  let first := core.num.U64.overflowing_add a b
  let second := core.num.U64.overflowing_add first.1
    (core.convert.num.FromU64Bool.from carry)
  have first_spec := Accumulation.add_digit a b
  have second_spec := Accumulation.add_digit first.1 (core.convert.num.FromU64Bool.from carry)
  have from_nat : (core.convert.num.FromU64Bool.from carry).val = carry.toNat := by
    cases carry <;> simp [core.convert.num.FromU64Bool.from]
  change first.1.val + first.2.toNat * radix = a.val + b.val at first_spec
  change second.1.val + second.2.toNat * radix =
    first.1.val + (core.convert.num.FromU64Bool.from carry).val at second_spec
  rw [from_nat] at second_spec
  have a_bound : a.val < radix := a.bv.isLt
  have b_bound : b.val < radix := b.bv.isLt
  have carry_bound : carry.toNat ≤ 1 := by cases carry <;> decide
  change second.1.val + (first.2 || second.2).toNat * radix = a.val + b.val + carry.toNat
  cases h₁ : first.2 <;> cases h₂ : second.2 <;>
    simp only [h₁, h₂, Bool.false_or, Bool.true_or, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, Nat.add_zero] at * <;> omega

theorem overflowing_add_loop_spec {N : Std.Usize} (left right : reference.Register N) :
    reference.Register.overflowing_add_loop left right false 0#usize ⦃ returned =>
      denote returned.2 + returned.1.toNat * radix ^ N.val = denote left + denote right ⦄ := by
  unfold reference.Register.overflowing_add_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => N.val - index.val)
    (inv := fun (current, carry, index) => index.val ≤ N.val ∧
      value current.limbs.val index.val + carry.toNat * radix ^ index.val =
        value left.limbs.val index.val + value right.limbs.val index.val ∧
      ∀ j, index.val ≤ j → j < N.val → current.limbs.val[j]!.val = left.limbs.val[j]!.val)
    (post := fun returned =>
      denote returned.2 + returned.1.toNat * radix ^ N.val = denote left + denote right)
    (body := fun (current, carry, index) => reference.Register.overflowing_add_loop.body right current carry index)
    (x := (left, false, 0#usize))
  · rintro ⟨current, carry, index⟩ ⟨bound, arithmetic, untouched⟩
    dsimp only
    by_cases inside : index.val < N.val
    · have admitted : index < N := by simpa using inside
      obtain ⟨a, read_current, a_value⟩ := spec_imp_exists
        (Array.index_usize_spec current.limbs index (by simpa using inside))
      obtain ⟨b, read_right, b_value⟩ := spec_imp_exists
        (Array.index_usize_spec right.limbs index (by simpa using inside))
      have a_digit : current.limbs.val[index.val]!.val = a.val := by
        have h : index.val < current.limbs.val.length := by simpa using inside
        simp only [getElem!_pos current.limbs.val index.val h, a_value]
      have b_digit : right.limbs.val[index.val]!.val = b.val := by
        have h : index.val < right.limbs.val.length := by simpa using inside
        simp only [getElem!_pos right.limbs.val index.val h, b_value]
      rcases first_eq : core.num.U64.overflowing_add a b with ⟨sum, first⟩
      rcases second_eq : core.num.U64.overflowing_add sum
        (core.convert.num.FromU64Bool.from carry) with ⟨output, second⟩
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec current.limbs index output (by simpa using inside))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : reference.Register.overflowing_add_loop.body right current carry index =
          ok (.cont (⟨current.limbs.set index output⟩, first || second, next)) := by
        unfold reference.Register.overflowing_add_loop.body
        rw [if_pos admitted, read_current, bind_tc_ok, read_right, bind_tc_ok]
        simp! only [lift, bind_tc_ok, first_eq, second_eq]
        rw [update_eq, bind_tc_ok]
        cases first <;> simp [advanced]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · have digit_equation : output.val + (first || second).toNat * radix =
            a.val + b.val + carry.toNat := by
          simpa only [first_eq, second_eq] using add_carry_digit a b carry
        have preserved := untouched index.val (Nat.le_refl _) inside
        change value (current.limbs.set index output).val next.val + _ = _
        rw [next_count, value_set_next _ _ _ inside]
        simp only [value_succ, b_digit, ← preserved, a_digit]
        have power : radix ^ (index.val + 1) = radix ^ index.val * radix := pow_succ _ _
        rw [power]
        have scaled := congrArg (fun n => n * radix ^ index.val) digit_equation
        nlinarith only [arithmetic, scaled]
      · intro j after within
        have same : (current.limbs.set index output).val[j]! = current.limbs.val[j]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne current.limbs index j output (by omega)
        rw [same]
        exact untouched j (by omega) within
    · have final_count : index.val = N.val := by omega
      have finished : ¬index < N := by simpa using inside
      simp only [reference.Register.overflowing_add_loop.body, if_neg finished, spec_ok]
      simpa only [final_count, denote] using arithmetic
  · simp [value_zero]

theorem overflowing_add_spec {N : Std.Usize} (left right : reference.Register N) :
    reference.Register.overflowing_add left right ⦃ returned =>
      denote returned.2 + returned.1.toNat * radix ^ N.val = denote left + denote right ⦄ :=
  overflowing_add_loop_spec left right

theorem overflowing_add_exact {N : Std.Usize} (left right : reference.Register N)
    (fits : denote left + denote right < radix ^ N.val) :
    ∃ result, reference.Register.overflowing_add left right = ok (false, result) ∧
      denote result = denote left + denote right := by
  obtain ⟨⟨carry, result⟩, called, arithmetic⟩ := spec_imp_exists (overflowing_add_spec left right)
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul,
    one_mul, Nat.add_zero] at arithmetic
  · exact ⟨result, called, arithmetic⟩
  · omega

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.add_carry_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.add_carry_digit
/-- info: 'Navier.SourceProofs.Arithmetic.overflowing_add_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.overflowing_add_loop_spec
/-- info: 'Navier.SourceProofs.Arithmetic.overflowing_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.overflowing_add_spec

/-- info: 'Navier.SourceProofs.Arithmetic.overflowing_add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.overflowing_add_exact
