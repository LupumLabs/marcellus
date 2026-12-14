import Navier.FreeSurfaceResponseResidualSource.WordAdmission

/-! Value identities for the duration constructor's little-endian digit writes.
These are array arithmetic lemmas only; actual source-call contact is supplied
by the freshly captured evolution functions. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseEvolutionSource.DurationDigits

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem one_limb_value {N : Usize} (index : Usize) (word : U64)
    (inside : index.val < N.val) :
    value ((Array.repeat N 0#u64).set index word).val N.val =
      word.val * radix ^ index.val := by
  have updated := value_set_weight (Array.repeat N 0#u64) index word N.val inside (Nat.le_refl _)
  have zero : (Array.repeat N 0#u64).val[index.val]! = 0#u64 := by
    simp only [Array.repeat_val, List.getElem!_replicate _ inside]
  simpa only [zero, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero,
    Navier.SourceProofs.Tolerance.value_repeat_zero _ (Nat.le_refl _), zero_add] using updated

theorem low_digit_exact (mantissa : U64) (offset : Nat) (index : Nat)
    (low : Nat) (low_value : low = (mantissa.val * 2 ^ offset) % radix)
    (offset_zero : offset = 0) :
    low * radix ^ index = mantissa.val * 2 ^ (64 * index + offset) := by
  have below : mantissa.val < radix := mantissa.bv.isLt
  rw [low_value, offset_zero, pow_zero, mul_one, Nat.mod_eq_of_lt below]
  simp only [add_zero, radix, ← pow_mul]

theorem joined_digits_exact (mantissa : U64) (index offset : Nat)
    (positive : 0 < offset) (small : offset < 64) :
    (mantissa.val * 2 ^ offset % radix) * radix ^ index +
      (mantissa.val / 2 ^ (64-offset)) * radix ^ (index+1) =
      mantissa.val * 2 ^ (64*index+offset) := by
  exact Navier.SourceProofs.Word.scaled_limb_split mantissa.val index offset (by omega)

theorem last_digit_exact (mantissa : U64) (index offset : Nat)
    (positive : 0 < offset) (small : offset < 64)
    (high_zero : mantissa.val / 2 ^ (64-offset) = 0) :
    (mantissa.val * 2 ^ offset % radix) * radix ^ index =
      mantissa.val * 2 ^ (64*index+offset) := by
  simpa only [high_zero, zero_mul, add_zero] using
    joined_digits_exact mantissa index offset positive small

end Navier.FreeSurfaceResponseEvolutionSource.DurationDigits
