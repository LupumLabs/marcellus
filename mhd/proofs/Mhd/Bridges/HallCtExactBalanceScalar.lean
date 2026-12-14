import Mhd.Generated.HallCtExactBalance
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! Exact dyadic scaling and the word ring used by the Hall CT replay. -/

namespace Mhd.HallCtExactBalanceScalar

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallCtExactBalance.hall_ct_energy_replay

set_option autoImplicit false

/-- The ring of the replay's 128-bit unsigned machine words. -/
abbrev Mod128 := ZMod (2 ^ 128)

/-- Interpret a machine word as a residue modulo `2^128`. -/
def lift128 (x : U128) : Mod128 := x.val

@[simp] theorem lift128_zero : lift128 0#u128 = 0 := rfl

@[simp] theorem lift128_wrapping_add (x y : U128) :
    lift128 (core.num.U128.wrapping_add x y) = lift128 x + lift128 y := by
  rw [lift128, core.num.U128.wrapping_add_val_eq, UScalar.size]
  change (((x.val + y.val) % (2 ^ 128) : ℕ) : Mod128) = _
  rw [ZMod.natCast_mod, Nat.cast_add]
  rfl

@[simp] theorem lift128_wrapping_mul (x y : U128) :
    lift128 (core.num.U128.wrapping_mul x y) = lift128 x * lift128 y := by
  rw [lift128, core.num.U128.wrapping_mul_val_eq, UScalar.size]
  change (((x.val * y.val) % (2 ^ 128) : ℕ) : Mod128) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]
  rfl

@[simp] theorem lift128_wrapping_sub (x y : U128) :
    lift128 (core.num.U128.wrapping_sub x y) = lift128 x - lift128 y := by
  rw [lift128, core.num.U128.wrapping_sub_val_eq, UScalar.size]
  change (((x.val + (2 ^ 128 - y.val)) % (2 ^ 128) : ℕ) : Mod128) = _
  have hy : y.val ≤ 2 ^ 128 := y.bv.isLt.le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, zero_sub]
  simp only [sub_eq_add_neg, lift128]

@[simp] theorem lift128_signed_cast {ty : IScalarTy} (x : IScalar ty) :
    lift128 (IScalar.hcast .U128 x) = (x.val : Mod128) := by
  rw [lift128, IScalar.hcast_val_eq]
  change (((x.val % ((2 ^ 128 : ℕ) : ℤ)).toNat : ℕ) : Mod128) = _
  rw [ZMod.natCast_toNat _ (Int.emod_nonneg _ (by norm_num)), ZMod.intCast_mod]

private theorem bind_ok {α β : Type} {action : Result α} {next : α → Result β} {out : β}
    (h : (do let value ← action; next value) = ok out) :
    ∃ value, action = ok value ∧ next value = ok out := by
  cases ha : action with
  | ok value => exact ⟨value, rfl, by simpa only [ha, bind_tc_ok] using h⟩
  | fail e => simp [ha] at h
  | div => simp [ha] at h

private theorem add_val {ty : IScalarTy} {x y z : IScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have hr := IScalar.add_equiv x y
  rw [h] at hr
  exact hr.2.1

private theorem sub_val {ty : IScalarTy} {x y z : IScalar ty} (h : x - y = ok z) :
    z.val = x.val - y.val := by
  have hr := IScalar.sub_equiv x y
  rw [h] at hr
  exact hr.2.1

private theorem neg_val {ty : IScalarTy} {x z : IScalar ty} (h : -. x = ok z) :
    z.val = -x.val := by
  change IScalar.tryMk ty (-x.val) = ok z at h
  have hr := IScalar.tryMk_eq ty (-x.val)
  rw [h] at hr
  exact hr.1

private theorem div_val {x y z : I128} (hy : 0 < y.val) (h : x / y = ok z) :
    z.val = x.val.tdiv y.val := by
  obtain ⟨z', hr, hv⟩ := IScalar.div_spec (x := x) (y := y) hy.ne' (by omega)
  rw [h] at hr
  cases hr
  exact hv

private theorem rem_val {x y z : I128} (hy : 0 < y.val) (h : x % y = ok z) :
    z.val = x.val.tmod y.val := by
  obtain ⟨z', hr, hv⟩ := spec_imp_exists (IScalar.rem_spec x (y := y) hy.ne')
  rw [h] at hr
  cases hr
  exact hv

private theorem shift_right_val {x out : U64} {bits : I32}
    (h0 : 0 ≤ bits.val) (h64 : bits.val < 64) (h : x >>> bits = ok out) :
    out.val = x.val / 2 ^ bits.val.toNat := by
  obtain ⟨out', hs, hv, _⟩ :=
    spec_imp_exists (U64.ShiftRight_IScalar_spec x bits h0 h64)
  rw [h] at hs
  cases hs
  simpa only [Nat.shiftRight_eq_div_pow, IScalar.toNat] using hv

private theorem lift128_shift_left {x out : U128} {bits : I64}
    (h0 : 0 ≤ bits.val) (h128 : bits.val < 128) (h : x <<< bits = ok out) :
    lift128 out = lift128 x * (2 : Mod128) ^ bits.val.toNat := by
  obtain ⟨out', hs, hv, _⟩ :=
    spec_imp_exists (U128.ShiftLeft_IScalar_spec x bits h0 h128)
  rw [h] at hs
  cases hs
  simp only [lift128, hv, Nat.shiftLeft_eq, IScalar.toNat, U128.size, U128.numBits,
    ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem two_pow_shift_val {ty bitsTy : IScalarTy} {one out : IScalar ty}
    {bits : IScalar bitsTy} (hone : one.val = 1)
    (h0 : 0 ≤ bits.val) (hsmall : bits.val.toNat < ty.numBits - 1)
    (h : one <<< bits = ok out) :
    out.val = 2 ^ bits.val.toNat := by
  have hWidth := ty.numBits_nonzero
  obtain ⟨out', hs, hv, _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_IScalar_spec one bits h0 (by omega))
  rw [h] at hs
  cases hs
  simp only [Int.shiftLeft_eq, IScalar.toNat, hone, one_mul] at hv
  rw [hv, show ty.numBits = ty.numBits - 1 + 1 by omega]
  apply Arith.Int.bmod_pow2_eq_of_inBounds
  · exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide) _)) (pow_nonneg (by decide) _)
  · exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall

private theorem unsigned_to_signed {ty : IScalarTy} {x : U64}
    (h : x.val < 2 ^ (ty.numBits - 1)) : (UScalar.hcast ty x).val = (x.val : ℤ) := by
  rw [UScalar.hcast_val_eq]
  have hWidth := ty.numBits_nonzero
  rw [show ty.numBits = ty.numBits - 1 + 1 by omega]
  apply Arith.Int.bmod_pow2_eq_of_inBounds
  · exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide) _)) (Int.natCast_nonneg _)
  · exact_mod_cast h

private theorem val_mask (x : U64) {mask : U64} (n : ℕ) (h : mask.val = 2 ^ n - 1) :
    (x &&& mask).val = x.val % 2 ^ n := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]

private theorem checked_add_val {x y out : I32} (h : I32.checked_add x y = some out) :
    out.val = x.val + y.val := by
  have hs := I32.checked_add_bv_spec x y
  change (match I32.checked_add x y with | some _ => _ | none => _) at hs
  rw [h] at hs
  exact hs.2.2.1

private theorem zpow_toNat {e : ℤ} (he : 0 ≤ e) :
    (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg he]

private theorem scaled_eq {c e b n : ℤ}
    (h : (n : ℝ) = (c : ℝ) * (2 : ℝ) ^ (e - b)) :
    (c : ℝ) * (2 : ℝ) ^ e = (n : ℝ) * (2 : ℝ) ^ b := by
  rw [h, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]

/-- The biased exponent field in a binary64 encoding. -/
def binary64ExponentField (bits : U64) : ℕ := bits.val / 2 ^ 52 % 2 ^ 11

private def binary64Magnitude (bits : U64) : ℤ :=
  let fraction : ℤ := ((bits.val % 2 ^ 52 : ℕ) : ℤ)
  if binary64ExponentField bits = 0 then fraction else fraction + 2 ^ 52

private def binary64Coefficient (bits : U64) : ℤ :=
  if bits.val < 2 ^ 63 then binary64Magnitude bits else -binary64Magnitude bits

private def binary64Exponent (bits : U64) : ℤ :=
  if binary64ExponentField bits = 0 then -1074 else (binary64ExponentField bits : ℤ) - 1075

/-- The real value of a binary64 word with a finite exponent field. -/
noncomputable def binary64Value (bits : U64) : ℝ :=
  (binary64Coefficient bits : ℝ) * (2 : ℝ) ^ binary64Exponent bits

/-- The real number represented by the replay's integer coefficient and signed exponent. -/
noncomputable def represented (value : scalar.Dyadic) : ℝ :=
  (value.coefficient.val : ℝ) * (2 : ℝ) ^ value.exponent.val

private theorem exponent_field_val {bits shifted : U64} (h : bits >>> 52#i32 = ok shifted) :
    (UScalar.hcast .I32 (shifted &&& 2047#u64)).val = (binary64ExponentField bits : ℤ) := by
  have hv : (shifted &&& 2047#u64).val = binary64ExponentField bits := by
    rw [val_mask _ 11 rfl, shift_right_val (by decide) (by decide) h]
    rfl
  rw [unsigned_to_signed, hv]
  rw [hv, binary64ExponentField]
  exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 11)) (by decide)

private theorem fraction_field_val (bits : U64) :
    (UScalar.hcast .I64 (bits &&& 4503599627370495#u64)).val = ((bits.val % 2 ^ 52 : ℕ) : ℤ) := by
  rw [unsigned_to_signed, val_mask _ 52 rfl]
  rw [val_mask _ 52 rfl]
  exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 52)) (by decide)

private theorem sign_field_zero {bits shifted : U64} (h : bits >>> 63#i32 = ok shifted) :
    shifted = 0#u64 ↔ bits.val < 2 ^ 63 := by
  rw [UScalar.eq_equiv, show (0#u64).val = 0 from rfl, shift_right_val (by decide) (by decide) h]
  change _ / 2 ^ 63 = 0 ↔ _
  simp only [Nat.div_eq_zero_iff, pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0), false_or]

/-- Successful decoding recovers the exact finite binary64 value, including either signed zero. -/
theorem decode_spec {bits : U64} {value : scalar.Dyadic}
    (h : scalar.decode bits = ok (some value)) :
    binary64ExponentField bits < 2047 ∧ represented value = binary64Value bits := by
  unfold scalar.decode at h
  obtain ⟨shifted, hshift, h⟩ := bind_ok h
  have hfield := exponent_field_val hshift
  simp only [lift, bind_tc_ok] at h
  split at h
  · cases h
  rename_i hfinite
  have hfield_lt : binary64ExponentField bits < 2047 := by
    have hlt : binary64ExponentField bits < 2048 := Nat.mod_lt _ (by decide)
    by_contra! hge
    apply hfinite
    apply IScalar.eq_of_val_eq
    rw [hfield]
    change (binary64ExponentField bits : ℤ) = 2047
    omega
  refine ⟨hfield_lt, ?_⟩
  obtain ⟨⟨magnitude, exponent⟩, hparts, h⟩ := bind_ok h
  have hparts_val : magnitude.val = binary64Magnitude bits ∧
      exponent.val = binary64Exponent bits := by
    split at hparts
    · rename_i hexp
      have hz := IScalar.val_eq_of_eq hexp
      rw [hfield] at hz
      change (binary64ExponentField bits : ℤ) = 0 at hz
      have hz' : binary64ExponentField bits = 0 := by exact_mod_cast hz
      cases hparts
      exact ⟨by simpa only [binary64Magnitude, hz', if_true] using fraction_field_val bits,
        by simp only [binary64Exponent, hz', if_true]; rfl⟩
    · rename_i hexp
      have hz : binary64ExponentField bits ≠ 0 := by
        intro hz
        apply hexp
        apply IScalar.eq_of_val_eq
        rw [hfield, hz]
        rfl
      obtain ⟨one, hone, hparts⟩ := bind_ok hparts
      obtain ⟨_, hadd, hparts⟩ := bind_ok hparts
      obtain ⟨_, hsub, hparts⟩ := bind_ok hparts
      cases hparts
      have hone_val := two_pow_shift_val rfl (by decide) (by decide) hone
      exact ⟨by rw [add_val hadd, fraction_field_val, hone_val, binary64Magnitude, if_neg hz]; rfl,
        by rw [sub_val hsub, hfield, binary64Exponent, if_neg hz]; rfl⟩
  obtain ⟨_, hsign, h⟩ := bind_ok h
  have hsign_eq := sign_field_zero hsign
  split at h
  · rename_i hz
    cases h
    simp only [represented, binary64Value, binary64Coefficient, if_pos (hsign_eq.mp hz),
      hparts_val.1, hparts_val.2]
  · rename_i hz
    obtain ⟨_, hneg, h⟩ := bind_ok h
    cases h
    simp only [represented, binary64Value, binary64Coefficient, if_neg (mt hsign_eq.mpr hz),
      neg_val hneg, hparts_val.1, hparts_val.2]

/-- Successful scaled decoding multiplies the exact binary64 value by the stated power of two. -/
theorem decode_scaled_spec {bits : U64} {power : I32} {value : scalar.Dyadic}
    (h : scalar.decode_scaled bits power = ok (some value)) :
    binary64ExponentField bits < 2047 ∧
      represented value = binary64Value bits * (2 : ℝ) ^ power.val := by
  unfold scalar.decode_scaled at h
  obtain ⟨found, hdecode, h⟩ := bind_ok h
  cases found with
  | none => cases h
  | some value' =>
    simp only [lift, bind_tc_ok] at h
    split at h
    · cases h
    · rename_i exponent hexp
      cases h
      obtain ⟨hfinite, hvalue⟩ := decode_spec hdecode
      refine ⟨hfinite, ?_⟩
      rw [← hvalue]
      change (value'.coefficient.val : ℝ) * (2 : ℝ) ^ exponent.val = _
      rw [checked_add_val hexp, zpow_add₀ (by norm_num), ← mul_assoc]
      rfl

/-- A successful bound is a strict power-of-two upper bound on a positive dyadic. -/
theorem upper_exponent_spec {value : scalar.Dyadic} {out : I32}
    (h : scalar.upper_exponent value = ok (some out)) :
    0 < represented value ∧ represented value < (2 : ℝ) ^ out.val := by
  unfold scalar.upper_exponent at h
  split at h
  · cases h
  rename_i hpos
  have hc0 : 0 < value.coefficient.val := lt_of_not_ge hpos
  obtain ⟨one, hone, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i hlt
  have hc1 : value.coefficient.val < (2 : ℤ) ^ (53 : ℕ) := by
    have hone_val := two_pow_shift_val rfl (by decide) (by decide) hone
    change ¬ one.val ≤ value.coefficient.val at hlt
    rw [hone_val] at hlt
    exact lt_of_not_ge hlt
  have hExp : out.val = value.exponent.val + 53 := checked_add_val (Result.ok.inj h)
  have he0 := zpow_pos (by norm_num : (0 : ℝ) < 2) value.exponent.val
  constructor
  · unfold represented
    exact mul_pos (by exact_mod_cast hc0) he0
  · rw [represented, hExp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm ((2 : ℝ) ^ _)]
    apply mul_lt_mul_of_pos_right _ he0
    rw [show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact_mod_cast hc1

/-- Success supplies an exact grid integer and its image in the replay ring. -/
theorem residue_spec {value : scalar.Dyadic} {base : I32} {out : U128}
    (h : scalar.residue value base = ok (some out)) :
    ∃ integer : ℤ, represented value = (integer : ℝ) * (2 : ℝ) ^ base.val ∧
      lift128 out = (integer : Mod128) := by
  unfold scalar.residue at h
  split at h
  · rename_i hz
    cases h
    exact ⟨0, by simp [represented, hz], by simp⟩
  simp only [lift, bind_tc_ok] at h
  obtain ⟨shift, hshift, h⟩ := bind_ok h
  have hs : shift.val = value.exponent.val - base.val := by
    rw [sub_val hshift, IScalar.val_mod_pow_greater_numBits .I64 value.exponent (by decide),
      IScalar.val_mod_pow_greater_numBits .I64 base (by decide)]
  split at h
  · rename_i hlarge
    change 128 ≤ shift.val at hlarge
    cases h
    refine ⟨value.coefficient.val * 2 ^ shift.val.toNat, scaled_eq ?_, ?_⟩
    · rw [← hs, zpow_toNat (by omega)]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    · have hd : (2 : ℤ) ^ 128 ∣ (2 : ℤ) ^ shift.val.toNat := pow_dvd_pow 2 (by omega)
      have hd' : ((2 ^ 128 : ℕ) : ℤ) ∣ value.coefficient.val * (2 : ℤ) ^ shift.val.toNat := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using dvd_mul_of_dvd_right hd value.coefficient.val
      exact lift128_zero.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd').symm
  rename_i hsmall
  change ¬ 128 ≤ shift.val at hsmall
  split at h
  · rename_i h0
    change 0 ≤ shift.val at h0
    obtain ⟨_, hlo, h⟩ := bind_ok h
    cases h
    refine ⟨value.coefficient.val * 2 ^ shift.val.toNat, scaled_eq ?_, ?_⟩
    · rw [← hs, zpow_toNat h0]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    · rw [lift128_shift_left h0 (by omega) hlo, lift128_signed_cast, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
  rename_i hneg
  change ¬ 0 ≤ shift.val at hneg
  obtain ⟨bits, hbits, h⟩ := bind_ok h
  have hb := neg_val hbits
  split at h
  · cases h
  rename_i hwidth
  change ¬ 64 ≤ bits.val at hwidth
  obtain ⟨divisor, hdivisor, h⟩ := bind_ok h
  have hbits_small : bits.val.toNat < IScalarTy.I128.numBits - 1 := by
    change _ < 127
    omega
  have hdivisor_val := two_pow_shift_val rfl (by omega) hbits_small hdivisor
  have hdivisor_pos : 0 < divisor.val := by
    rw [hdivisor_val]
    exact pow_pos (by decide) _
  obtain ⟨remainder, hrem, h⟩ := bind_ok h
  simp only [bne_iff_ne] at h
  split at h
  · cases h
  rename_i hrem0
  have hrem_zero : remainder.val = 0 := IScalar.val_eq_of_eq (not_ne_iff.mp hrem0)
  obtain ⟨quotient, hquot, h⟩ := bind_ok h
  cases h
  have hcoeff := IScalar.val_mod_pow_greater_numBits .I128 value.coefficient (by decide)
  have hproduct := Int.tdiv_mul_add_tmod (IScalar.cast .I128 value.coefficient).val divisor.val
  rw [← div_val hdivisor_pos hquot, ← rem_val hdivisor_pos hrem, hrem_zero, add_zero,
    hdivisor_val, hcoeff] at hproduct
  refine ⟨quotient.val, scaled_eq ?_, lift128_signed_cast quotient⟩
  have hsneg : value.exponent.val - base.val = -bits.val := by omega
  rw [hsneg, zpow_neg, zpow_toNat (by omega)]
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (by norm_num))).2
  exact_mod_cast hproduct

end Mhd.HallCtExactBalanceScalar
