import Navier.FreeSurfaceResponseEvolutionSource.Funs
import Navier.FreeSurfaceResponseEvolutionSource.DurationDigits
import Navier.FreeSurfaceResponseResidualSource.RegisterOps

/-! Exact value of successful duration packing. Capacity refusal is retained. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseEvolutionSource.DurationPacking

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual
open Navier.FreeSurfaceResponseResidualSource
open DurationDigits

set_option backward.isDefEq.respectTransparency false in
theorem shifted_duration_word_spec (word : U64) (shift : Usize) :
    evolution.shifted_duration_word word shift ⦃ returned =>
      RegisterOps.Meaning (fun output => denote output = word.val * 2 ^ shift.val) returned ⦄ := by
  obtain ⟨index, divided, index_value⟩ := spec_imp_exists
    (Usize.div_spec shift (y := 64#usize) (by decide))
  obtain ⟨remainder, reduced, remainder_value⟩ := spec_imp_exists
    (Usize.rem_spec shift (y := 64#usize) (by decide))
  have index_eq : index.val = shift.val / 64 := by scalar_tac
  have remainder_eq : remainder.val = shift.val % 64 := by scalar_tac
  let offset := UScalar.cast .U32 remainder
  have offset_eq : offset.val = shift.val % 64 := by
    change (UScalar.cast .U32 remainder).val = _
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 remainder (by scalar_tac)]
    exact remainder_eq
  have offset_small : offset.val < 64 := by omega
  have decomposed : 64 * index.val + offset.val = shift.val := by omega
  unfold evolution.shifted_duration_word
  simp! only [divided, reduced, lift, bind_tc_ok, evolution.DURATION_LIMBS]
  by_cases outside : index >= 17#usize
  · simp only [if_pos outside, spec_ok, RegisterOps.Meaning]
  · have inside : index.val < 17 := by scalar_tac
    obtain ⟨⟨old, back⟩, accessed, _, back_eq⟩ := spec_imp_exists
      (Array.index_mut_usize_spec (Array.repeat 17#usize 0#u64) index (by scalar_tac))
    rw [back_eq] at accessed
    obtain ⟨low, shifted, low_value, _⟩ := spec_imp_exists
      (U64.ShiftLeft_spec word offset offset_small)
    have low_eq : low.val = (word.val * 2 ^ offset.val) % radix := by
      simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using low_value
    have stored_low : value ((Array.repeat 17#usize 0#u64).set index low).val 17 =
        low.val * radix ^ index.val := by
      simpa only [show (17#usize : Usize).val = 17 from rfl] using
        one_limb_value (N := 17#usize) index low inside
    rw [if_neg outside, accessed, bind_tc_ok]
    dsimp! only
    rw [shifted, bind_tc_ok]
    by_cases offset_zero : offset = 0#u32
    · have zero_value : offset.val = 0 := by rw [offset_zero]; rfl
      have source_zero : UScalar.cast .U32 remainder = 0#u32 := offset_zero
      simp only [source_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        reference.Register.from_limbs, bind_tc_ok, spec_ok, RegisterOps.Meaning]
      change value ((Array.repeat 17#usize 0#u64).set index low).val 17 = _
      rw [stored_low]
      exact (low_digit_exact word offset.val index.val low.val low_eq zero_value).trans
        (congrArg (fun power => word.val * 2 ^ power) decomposed)
    · have offset_positive : 0 < offset.val := by scalar_tac
      have flag : (UScalar.cast .U32 remainder != 0#u32) = true := by
        exact (show (offset != 0#u32) = true by simp [offset_zero])
      obtain ⟨inverse, subtracted, inverse_value⟩ := spec_imp_exists
        (U32.sub_spec (x := 64#u32) (y := offset) (by scalar_tac))
      have source_subtracted : 64#u32 - UScalar.cast .U32 remainder = ok inverse := subtracted
      have inverse_eq : inverse.val = 64 - offset.val := by scalar_tac
      have inverse_small : inverse.val < 64 := by omega
      obtain ⟨high, right_shift, high_value, _⟩ := spec_imp_exists
        (U64.ShiftRight_spec word inverse inverse_small)
      have high_eq : high.val = word.val / 2 ^ (64 - offset.val) := by
        simpa only [Nat.shiftRight_eq_div_pow, inverse_eq] using high_value
      obtain ⟨next, added, added_value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_eq : next.val = index.val + 1 := by scalar_tac
      simp only [flag, ↓reduceIte, source_subtracted, bind_tc_ok, right_shift, added]
      by_cases next_inside : next < 17#usize
      · have next_bound : next.val < 17 := by scalar_tac
        obtain ⟨updated, update, same⟩ := spec_imp_exists
          (Array.update_spec ((Array.repeat 17#usize 0#u64).set index low) next high (by scalar_tac))
        subst updated
        have stored_pair :
            value (((Array.repeat 17#usize 0#u64).set index low).set next high).val 17 =
              low.val * radix ^ index.val + high.val * radix ^ next.val := by
          simpa only [show (17#usize : Usize).val = 17 from rfl] using
            Navier.SourceProofs.Tolerance.two_limb_value (N := 17#usize) index next low high
              inside next_bound (by omega)
        simp only [if_pos next_inside, update, bind_tc_ok, reference.Register.from_limbs,
          spec_ok, RegisterOps.Meaning]
        change value (((Array.repeat 17#usize 0#u64).set index low).set next high).val 17 = _
        rw [stored_pair, low_eq, high_eq, next_eq]
        exact (joined_digits_exact word index.val offset.val offset_positive offset_small).trans
          (congrArg (fun power => word.val * 2 ^ power) decomposed)
      · simp only [if_neg next_inside]
        by_cases high_zero : high = 0#u64
        · have high_zero_value : word.val / 2 ^ (64 - offset.val) = 0 := by
            rw [← high_eq, high_zero]
            rfl
          simp only [high_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            reference.Register.from_limbs, bind_tc_ok, spec_ok, RegisterOps.Meaning]
          change value ((Array.repeat 17#usize 0#u64).set index low).val 17 = _
          rw [stored_low, low_eq]
          exact (last_digit_exact word index.val offset.val offset_positive offset_small high_zero_value).trans
            (congrArg (fun power => word.val * 2 ^ power) decomposed)
        · have high_flag : (high != 0#u64) = true := by simp [high_zero]
          simp only [high_flag, ↓reduceIte, spec_ok, RegisterOps.Meaning]

theorem shifted_duration_word_successful (word : U64) (shift : Usize)
    (output : reference.Register 17#usize)
    (called : evolution.shifted_duration_word word shift = ok (.Ok output)) :
    denote output = word.val * 2 ^ shift.val := by
  have result := shifted_duration_word_spec word shift
  simpa only [called, spec_ok, RegisterOps.Meaning] using result

end Navier.FreeSurfaceResponseEvolutionSource.DurationPacking
