import Navier.Arithmetic.Product
import Navier.Arithmetic.ShiftedLimb
import Navier.Release.AuditBoundary

/-! Exact placement of the audit's full scalar products. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

set_option exponentiation.threshold 8192

theorem shifted_loop_spec {INPUT OUTPUT : Std.Usize} (source : reference.Register INPUT)
    (shift : Std.Usize) (initial : Array Std.U64 OUTPUT) :
    shifted_loop source shift initial 0#usize ⦃ returned =>
      value returned.val OUTPUT.val = denote source * 2 ^ shift.val % radix ^ OUTPUT.val ⦄ := by
  unfold shifted_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => OUTPUT.val - index.val)
    (inv := fun (words, index) => index.val ≤ OUTPUT.val ∧
      value words.val index.val = denote source * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned =>
      value returned.val OUTPUT.val = denote source * 2 ^ shift.val % radix ^ OUTPUT.val)
    (body := fun (words, index) => shifted_loop.body source shift words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < OUTPUT.val
    · have admitted : index < OUTPUT := by simpa using inside
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec source shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by simpa using inside))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : shifted_loop.body source shift words index =
          ok (.cont (words.set index limb, next)) := by
        simp [shifted_loop.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ inside, arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote source * 2 ^ shift.val)).symm
    · have finished : ¬index < OUTPUT := by simpa using inside
      have final_count : index.val = OUTPUT.val := by omega
      simp only [shifted_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

theorem shifted_spec {INPUT : Std.Usize} (OUTPUT : Std.Usize)
    (source : reference.Register INPUT) (shift : Std.Usize) :
    shifted OUTPUT source shift ⦃ returned =>
      denote returned = denote source * 2 ^ shift.val % radix ^ OUTPUT.val ⦄ := by
  obtain ⟨words, called, arithmetic⟩ := spec_imp_exists
    (shifted_loop_spec source shift (Array.repeat OUTPUT 0#u64))
  simpa only [shifted, called, bind_tc_ok, spec_ok, denote] using arithmetic

theorem extend_product_loop_spec (low : reference.Register 33#usize)
    (initial : Array Std.U64 34#usize) :
    extend_product_loop low initial 0#usize ⦃ returned =>
      value returned.val 33 = denote low ⦄ := by
  unfold extend_product_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 33 - index.val)
    (inv := fun (words, index) => index.val ≤ 33 ∧
      value words.val index.val = value low.limbs.val index.val)
    (post := fun returned => value returned.val 33 = denote low)
    (body := fun (words, index) => extend_product_loop.body low words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 33
    · have admitted : index < 33#usize := by scalar_tac
      obtain ⟨limb, read_eq, limb_value⟩ := spec_imp_exists
        (Array.index_usize_spec low.limbs index (by scalar_tac))
      have digit : low.limbs.val[index.val]!.val = limb.val := by
        have h : index.val < low.limbs.val.length := by simpa using inside
        simp only [getElem!_pos low.limbs.val index.val h, limb_value]
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : extend_product_loop.body low words index =
          ok (.cont (words.set index limb, next)) := by
        simp [extend_product_loop.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ (by scalar_tac), value_succ, digit, arithmetic]
    · have finished : ¬index < 33#usize := by scalar_tac
      have final_count : index.val = 33 := by omega
      simp only [extend_product_loop.body, if_neg finished, spec_ok]
      change value words.val 33 = value low.limbs.val 33
      simpa only [final_count] using arithmetic
  · simp [value_zero]

theorem extend_product_spec (low : reference.Register 33#usize) (high : Std.U64) :
    extend_product low high ⦃ returned =>
      denote returned = denote low + high.val * radix ^ 33 ⦄ := by
  obtain ⟨copied, copy_eq, arithmetic⟩ := spec_imp_exists
    (extend_product_loop_spec low (Array.repeat 34#usize 0#u64))
  obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
    (Array.update_spec copied 33#usize high (by scalar_tac))
  subst updated
  simp only [extend_product, copy_eq, bind_tc_ok, update_eq, spec_ok, denote]
  exact (value_set_next copied 33#usize high (by scalar_tac)).trans
    (by simpa [denote] using arithmetic)

theorem product_mod_spec (source : reference.Register 33#usize)
    (factor : binary64.Nonnegative) :
    product source factor ⦃ returned =>
      denote returned = denote source * factor.significand.val * 2 ^ factor.shift.val %
        radix ^ 66 ⦄ := by
  obtain ⟨⟨low, high⟩, multiplied, exact_product⟩ := spec_imp_exists
    (mul_word_spec source factor.significand)
  obtain ⟨full, extended, exact_extension⟩ := spec_imp_exists (extend_product_spec low high)
  obtain ⟨result, shifted_eq, exact_shift⟩ := spec_imp_exists
    (shifted_spec 66#usize full factor.shift)
  simp! only [product, binary64.Nonnegative.parts, bind_tc_ok, multiplied, extended,
    shifted_eq, spec_ok]
  rw [exact_extension] at exact_shift
  change denote low + high.val * radix ^ 33 = denote source * factor.significand.val at exact_product
  rw [exact_product] at exact_shift
  exact exact_shift

theorem product_bound (source : reference.Register 33#usize)
    (factor : binary64.Nonnegative) (small : factor.significand.val < 2 ^ 53)
    (bounded : factor.shift.val ≤ 2045) :
    denote source * factor.significand.val * 2 ^ factor.shift.val < 2 ^ 4210 := by
  have register_bound : denote source < 2 ^ 2112 := by
    have bound := denote_bound source
    change denote source < (2 ^ 64) ^ 33 at bound
    rw [← pow_mul] at bound
    exact bound
  have small_product : denote source * factor.significand.val < 2 ^ 2165 := by
    calc
      _ ≤ denote source * 2 ^ 53 := Nat.mul_le_mul_left _ (Nat.le_of_lt small)
      _ < 2 ^ 2112 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right register_bound (by positivity)
      _ = 2 ^ 2165 := by rw [← pow_add]
  calc
    _ ≤ denote source * factor.significand.val * 2 ^ 2045 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bounded)
    _ < 2 ^ 2165 * 2 ^ 2045 := Nat.mul_lt_mul_of_pos_right small_product (by positivity)
    _ = 2 ^ 4210 := by rw [← pow_add]

theorem product_capacity (source : reference.Register 33#usize)
    (factor : binary64.Nonnegative) (small : factor.significand.val < 2 ^ 53)
    (bounded : factor.shift.val ≤ 2045) :
    denote source * factor.significand.val * 2 ^ factor.shift.val < radix ^ 66 := by
  refine (product_bound source factor small bounded).trans_le ?_
  change 2 ^ 4210 ≤ (2 ^ 64) ^ 66
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem product_spec (source : reference.Register 33#usize) (word : Std.U64)
    (factor : binary64.Nonnegative)
    (actual : binary64.Nonnegative.from_bits word = ok (.Ok factor)) :
    product source factor ⦃ returned => denote returned = denote source * Word.magnitude word ⦄ := by
  obtain ⟨_, exact_word, small, bounded⟩ := decoded_return word factor actual
  obtain ⟨result, called, arithmetic⟩ := spec_imp_exists (product_mod_spec source factor)
  rw [Nat.mod_eq_of_lt (product_capacity source factor small bounded),
    Nat.mul_assoc, exact_word] at arithmetic
  simpa only [called, spec_ok] using arithmetic

theorem register_spec (word : Std.U64) (decoded : binary64.Nonnegative)
    (actual : binary64.Nonnegative.from_bits word = ok (.Ok decoded)) :
    register decoded ⦃ returned => denote returned = Word.magnitude word ⦄ := by
  obtain ⟨admitted, exact_word, _, _⟩ := decoded_return word decoded actual
  let source : reference.Register 1#usize := ⟨Array.make 1#usize [decoded.significand]⟩
  have source_value : denote source = decoded.significand.val := by
    simp [source, denote, value_succ, value_zero]
    rfl
  obtain ⟨result, called, arithmetic⟩ := spec_imp_exists (shifted_spec 33#usize source decoded.shift)
  rw [source_value, exact_word] at arithmetic
  have fits : Word.magnitude word < radix ^ 33 := by
    calc
      _ < 2 ^ 2098 := Word.magnitude_bound word admitted.1
      _ ≤ radix ^ 33 := by
        change 2 ^ 2098 ≤ (2 ^ 64) ^ 33
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
  change denote result = Word.magnitude word % radix ^ 33 at arithmetic
  rw [Nat.mod_eq_of_lt fits] at arithmetic
  dsimp only [source] at called
  simpa! only [register, binary64.Nonnegative.parts, bind_tc_ok,
    from_limbs_spec, called, spec_ok] using arithmetic

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.extend_product_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.extend_product_loop_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.extend_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.extend_product_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.shifted_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.shifted_loop_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.shifted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.shifted_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.product_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.product_mod_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.product_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.product_capacity
/-- info: 'Navier.SourceProofs.ReleaseAudit.product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.product_bound
/-- info: 'Navier.SourceProofs.ReleaseAudit.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.product_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.register_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.register_spec
