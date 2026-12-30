import Navier.WideCapture.Fields

/-! Finite nonzero words normalize without rounding. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.SourceProofs.Word (fraction_bound fraction_value)
open Navier.ExactRoundCapture (clz value_eq spacing)

/-- Unbiased exponent of the leading bit for a finite nonzero word. -/
def binade (x : U64) : ℤ :=
  if exponent x = 0 then (Nat.log 2 (fraction x) : ℤ) - 1074
  else (exponent x : ℤ) - 1023

structure Digits (x tail : U64) (own : I64) : Prop where
  small : tail.val < 2^52
  range : -1074 ≤ own.val ∧ own.val ≤ 1023
  power : own.val = binade x
  exact : realValue x =
    signedBy (negative x) (((2^52 + tail.val : ℕ) : ℝ) * 2^(own.val - 52))

/-- Leading-zero count determines the exact shift into the implicit bit. -/
private theorem shift (f : U64) (nz : 0 < f.val) (small : f.val < 2^52) :
    ∃ n : U32, core.num.U64.leading_zeros f - 11#u32 = ok n ∧
      n.val + Nat.log 2 f.val = 52 ∧
      2^52 ≤ f.val * 2^n.val ∧ f.val * 2^n.val < 2^53 := by
  have log := Nat.log_lt_of_lt_pow nz.ne' small
  have count := clz f nz
  obtain ⟨n, run, eq⟩ := spec_imp_exists (U32.sub_spec
    (x := core.num.U64.leading_zeros f) (y := 11#u32) (by scalar_tac))
  have bits : n.val + Nat.log 2 f.val = 52 := by scalar_tac
  refine ⟨n, run, bits, ?_, ?_⟩
  · have le := Nat.mul_le_mul_right (2^n.val) (Nat.pow_log_le_self 2 nz.ne')
    rwa [← pow_add, Nat.add_comm, bits] at le
  · have lt := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) f.val) (Nat.two_pow_pos n.val)
    rwa [← pow_add, show Nat.log 2 f.val + 1 + n.val = 53 by omega] at lt

theorem subnormal_spec (x f : U64) (hz : exponent x = 0) (frac : f.val = fraction x)
    (nz : 0 < f.val) :
    normalize.subnormal f ⦃ p => Digits x p.1 p.2 ⦄ := by
  obtain ⟨n, shr, bits, lo, hi⟩ := shift f nz (frac ▸ fraction_bound x)
  obtain ⟨w, move, eq, _⟩ := spec_imp_exists (U64.ShiftLeft_spec f n (by omega))
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)] at eq
  have cast : (UScalar.hcast .I64 n).val = n.val := by
    have h := UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)
    simpa only [lift, spec_ok] using h
  obtain ⟨own, sub, power⟩ := spec_imp_exists (I64.sub_spec
    (x := (-1022)#i64) (y := UScalar.hcast .I64 n) (by scalar_tac) (by scalar_tac))
  change own.val = -1022 - (UScalar.hcast .I64 n).val at power
  rw [cast] at power
  simp! only [normalize.subnormal, lift, shr, move, fraction_mask, sub, bind_tc_ok, spec_ok]
  refine ⟨by rw [fraction_value]; exact fraction_bound _, by omega,
    by rw [binade, if_pos hz, ← frac]; omega, ?_⟩
  have identity : 2^52 + fraction w = f.val * 2^n.val := by
    unfold fraction
    omega
  rw [value_eq, magnitude, if_pos hz, ← frac, fraction_value, identity, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    spacing, show (n.val : ℤ) + (own.val - 52) = (↑(0 : ℕ) : ℤ) - 1074 by omega]

theorem normal_spec (x field tail : U64) (exp : field.val = exponent x)
    (frac : tail.val = fraction x) (hz : exponent x ≠ 0) (hf : exponent x < 2047) :
    ∃ own, UScalar.hcast .I64 field - 1023#i64 = ok own ∧ Digits x tail own := by
  have cast : (UScalar.hcast .I64 field).val = field.val := by
    have h := UScalar.hcast_inBounds_spec .I64 field (by scalar_tac)
    simpa only [lift, spec_ok] using h
  obtain ⟨own, sub, power⟩ := spec_imp_exists (I64.sub_spec
    (x := UScalar.hcast .I64 field) (y := 1023#i64) (by scalar_tac) (by scalar_tac))
  change own.val = (UScalar.hcast .I64 field).val - 1023 at power
  rw [cast, exp] at power
  refine ⟨own, sub, by rw [frac]; exact fraction_bound _, by omega,
    by rwa [binade, if_neg hz], ?_⟩
  rw [value_eq, magnitude, if_neg hz, frac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, spacing, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    show ((exponent x - 1 : ℕ) : ℤ) + (↑(0 : ℕ) - 1074) = own.val - 52 by omega]

/-- info: 'Navier.WideCapture.subnormal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subnormal_spec

/-- info: 'Navier.WideCapture.normal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_spec

end
end Navier.WideCapture
