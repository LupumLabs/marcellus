import Navier.ExactSumCapture.Funs
import Navier.Word

/-! The integer returned by `unpack` in units of the least positive binary64. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture Navier.SourceProofs.Word

set_option autoImplicit false
set_option exponentiation.threshold 8192

/-- Both signed zeros decode to a zero significand, with the subnormal exponent. -/
theorem unpack_fields (bits : U64) (finite : exponent bits < 2047) :
    ∃ m e, kulisch.unpack bits = ok (m, e) ∧ m.val < 2 ^ 53 ∧
      -1074 ≤ e.val ∧ e.val ≤ 971 ∧
      e.val = (if exponent bits = 0 then -1074 else (exponent bits : ℤ) - 1075) ∧
      m.val * 2 ^ (e.val + 1074).toNat = magnitude bits := by
  obtain ⟨high, shift, value, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec bits 52#i32 (by decide) (by decide))
  have field := exponent_value bits high (by simpa using value)
  let power := UScalar.hcast .I32 (high &&& 2047#u64)
  have cast : power.val = exponent bits := by
    have bound : ((high &&& 2047#u64).val : ℤ) ≤ IScalar.max .I32 := by
      rw [field]
      scalar_tac
    have spec := UScalar.hcast_inBounds_spec .I32 (high &&& 2047#u64) bound
    simpa only [lift, spec_ok, field] using spec
  have fractionLt := fraction_bound bits
  simp only [kulisch.unpack, shift, lift, bind_tc_ok, hidden_bit]
  by_cases small : exponent bits = 0
  · have zero : power = 0#i32 := IScalar.eq_of_val_eq (by rw [cast, small]; rfl)
    rw [if_pos zero]
    refine ⟨_, _, rfl, ?_, by decide, by decide, by rw [if_pos small]; rfl, ?_⟩
    · rw [fraction_value]; omega
    · rw [fraction_value, magnitude, if_pos small]
      exact Nat.mul_one _
  · have normal : power ≠ 0#i32 := by scalar_tac
    obtain ⟨e, sub, diff⟩ := spec_imp_exists
      (I32.sub_spec (x := power) (y := 1075#i32) (by scalar_tac) (by scalar_tac))
    rw [if_neg normal]
    dsimp only [power] at sub
    simp only [sub, bind_tc_ok]
    change e.val = power.val - 1075 at diff
    refine ⟨_, e, rfl, ?_, by omega, by omega, by rw [if_neg small, diff, cast], ?_⟩
    · rw [significand_value]; omega
    · rw [magnitude, if_neg small, significand_value,
        show (e.val + 1074).toNat = exponent bits - 1 by omega]

theorem unpack_spec (bits : U64) (finite : exponent bits < 2047) :
    ∃ m e, kulisch.unpack bits = ok (m, e) ∧ m.val < 2 ^ 53 ∧
      -1074 ≤ e.val ∧ e.val ≤ 971 ∧
      m.val * 2 ^ (e.val + 1074).toNat = magnitude bits := by
  obtain ⟨m, e, call, hm, lo, hi, _, eq⟩ := unpack_fields bits finite
  exact ⟨m, e, call, hm, lo, hi, eq⟩

/-- The binary point is 68 limbs above the bottom of the window. -/
theorem unpack_fixed (bits : U64) (finite : exponent bits < 2047) :
    ∃ m e, kulisch.unpack bits = ok (m, e) ∧ m.val < 2 ^ 53 ∧
      3278 ≤ e.val + 4352 ∧ e.val + 4352 ≤ 5323 ∧
      m.val * 2 ^ (e.val + 4352).toNat = magnitude bits * 2 ^ 3278 := by
  obtain ⟨m, e, call, hm, lo, hi, units⟩ := unpack_spec bits finite
  refine ⟨m, e, call, hm, by omega, by omega, ?_⟩
  rw [← units, mul_assoc, ← pow_add, show (e.val + 4352).toNat = (e.val + 1074).toNat + 3278 by omega]

/-- info: 'Navier.ExactSumCapture.unpack_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unpack_fixed

end Navier.ExactSumCapture
