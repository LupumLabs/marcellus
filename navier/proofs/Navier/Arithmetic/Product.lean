import Navier.Arithmetic.Register
import Navier.Tolerance

/-! Full limb products retain the carry beyond the fixed register. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Tolerance

namespace Navier.SourceProofs.Arithmetic

theorem mul_word_loop_spec {N : Std.Usize} (source : reference.Register N)
    (factor : Std.U64) (initial : Array Std.U64 N) :
    reference.Register.mul_word_loop source factor initial 0#u128 0#usize ⦃ returned =>
      value returned.1.val N.val + returned.2.val * radix ^ N.val =
        denote source * factor.val ∧ returned.2.val < radix ⦄ := by
  unfold reference.Register.mul_word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => N.val - index.val)
    (inv := fun (product, carry, index) => index.val ≤ N.val ∧
      value product.val index.val + carry.val * radix ^ index.val =
        value source.limbs.val index.val * factor.val ∧ carry.val < radix)
    (post := fun returned => value returned.1.val N.val + returned.2.val * radix ^ N.val =
      denote source * factor.val ∧ returned.2.val < radix)
    (body := fun (product, carry, index) =>
      reference.Register.mul_word_loop.body source factor product carry index)
    (x := (initial, 0#u128, 0#usize))
  · rintro ⟨product, carry, index⟩ ⟨bound, arithmetic, small_carry⟩
    dsimp only
    by_cases inside : index.val < N.val
    · have admitted : index < N := by simpa using inside
      obtain ⟨limb, read_eq, limb_value⟩ := spec_imp_exists
        (Array.index_usize_spec source.limbs index (by simpa using inside))
      have digit : source.limbs.val[index.val]!.val = limb.val := by
        have h : index.val < source.limbs.val.length := by simpa using inside
        simp only [getElem!_pos source.limbs.val index.val h, limb_value]
      obtain ⟨wide, next_carry, wide_eq, carry_eq, exact_digit, next_small⟩ :=
        product_digit limb factor carry small_carry
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec product index (UScalar.cast .U64 wide) (by simpa using inside))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : reference.Register.mul_word_loop.body source factor product carry index =
          ok (.cont (product.set index (UScalar.cast .U64 wide), next_carry, next)) := by
        unfold reference.Register.mul_word_loop.body
        simp! only [if_pos admitted, read_eq, bind_tc_ok, lift]
        rw [← bind_assoc_eq, wide_eq, bind_tc_ok]
        simp only [update_eq, bind_tc_ok, carry_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, next_small⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by simpa using inside), value_succ, digit, pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) exact_digit
      nlinarith only [arithmetic, scaled]
    · have finished : ¬index < N := by simpa using inside
      have final_count : index.val = N.val := by omega
      unfold reference.Register.mul_word_loop.body
      simp only [if_neg finished, spec_ok]
      simpa only [final_count, denote] using And.intro arithmetic small_carry
  · simp [value_zero, radix]

theorem mul_word_spec {N : Std.Usize} (source : reference.Register N) (factor : Std.U64) :
    reference.Register.mul_word source factor ⦃ returned =>
      denote returned.1 + returned.2.val * radix ^ N.val = denote source * factor.val ⦄ := by
  obtain ⟨⟨product, carry⟩, called, arithmetic, bounded⟩ := spec_imp_exists
    (mul_word_loop_spec source factor (Array.repeat N 0#u64))
  have cast_value : (UScalar.cast .U64 carry).val = carry.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact bounded
  unfold reference.Register.mul_word
  simp! only [called, bind_tc_ok, lift, spec_ok, denote, cast_value]
  exact arithmetic

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.mul_word_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.mul_word_loop_spec
/-- info: 'Navier.SourceProofs.Arithmetic.mul_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.mul_word_spec
