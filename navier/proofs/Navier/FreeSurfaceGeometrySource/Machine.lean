import Navier.FreeSurfaceGeometrySource.Dyadic

/-! Narrow value-preserving machine conversions used by the actual decoder.
Each shift proves both a valid count and value-range safety before use. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource Aeneas.Arith

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Machine

theorem u64_to_i128 (word : U64) : (UScalar.hcast .I128 word).val = word.val := by
  have specification := UScalar.hcast_inBounds_spec .I128 word (by scalar_tac)
  simpa only [lift, spec_ok] using specification

theorem bounded_u32 (word : Usize) (small : word.val < 127) :
    (UScalar.cast .U32 word).val = word.val := by
  have specification := UScalar.cast_inBounds_spec .U32 word (by scalar_tac)
  simpa only [lift, spec_ok] using specification

theorem u64_successor (word : U64) :
    ∃ returned, (UScalar.hcast .I128 word + 1#i128) = ok returned ∧
      returned.val = (word.val : ℤ)+1 := by
  have cast := u64_to_i128 word
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists
    (I128.add_spec (x := UScalar.hcast .I128 word) (y := 1#i128)
      (by scalar_tac) (by scalar_tac))
  exact ⟨returned, called, by simpa only [cast, show (1#i128).val = 1 from rfl] using meaning⟩

theorem i32_scaled (word : I32) :
    ∃ returned, (core.convert.num.FromI128I32.from word * 281474976710656#i128) = ok returned ∧
      returned.val = word.val*281474976710656 := by
  have cast := core.convert.num.FromI128I32.from_val_eq word
  obtain ⟨returned, called, meaning⟩ := spec_imp_exists
    (I128.mul_spec (x := core.convert.num.FromI128I32.from word) (y := 281474976710656#i128)
      (by scalar_tac) (by scalar_tac))
  exact ⟨returned, called,
    by simpa only [cast, show (281474976710656#i128).val = 281474976710656 from rfl] using meaning⟩

theorem positive_power (amount : U32) (small : amount.val < 127) :
    ∃ returned, (1#i128 <<< amount) = ok returned ∧
      returned.val = (2 : ℤ)^amount.val := by
  obtain ⟨returned, called, meaning, _⟩ := spec_imp_exists
    (I128.ShiftLeft_spec 1#i128 amount (by omega))
  refine ⟨returned, called, ?_⟩
  rw [meaning]
  simp only [Int.shiftLeft_eq, show (1#i128).val = 1 from rfl, one_mul,
    I128.size, I128.numBits]
  apply Int.bmod_pow2_eq_of_inBounds' 128 _ (by decide)
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · exact pow_lt_pow_right₀ (by norm_num) small

theorem u64_power (amount : Usize) (small : amount.val < 64) :
    ∃ returned, (1#u64 <<< amount) = ok returned ∧ returned.val = 2^amount.val := by
  obtain ⟨returned, called, meaning, _⟩ := spec_imp_exists
    (U64.ShiftLeft_spec 1#u64 amount small)
  refine ⟨returned, called, ?_⟩
  rw [meaning]
  simp only [Nat.shiftLeft_eq, show (1#u64).val = 1 from rfl, one_mul,
    U64.size, U64.numBits]
  apply Nat.mod_eq_of_lt
  exact Nat.pow_lt_pow_right (by decide) small

theorem u64_quotient (word : U64) (amount : Usize) (small : amount.val < 64) :
    ∃ returned, (word >>> amount) = ok returned ∧
      returned.val = word.val / 2^amount.val := by
  obtain ⟨returned, called, meaning, _⟩ := spec_imp_exists
    (U64.ShiftRight_spec word amount small)
  exact ⟨returned, called, by simpa only [Nat.shiftRight_eq_div_pow] using meaning⟩

theorem mask_value (word mask : U64) (amount : ℕ)
    (meaning : mask.val = 2^amount-1) :
    (word &&& mask).val = word.val % 2^amount := by
  rw [UScalar.val_and, meaning]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

#print axioms positive_power
#print axioms u64_power
#print axioms u64_quotient
#print axioms mask_value

end Navier.FreeSurfaceGeometrySource.Machine
