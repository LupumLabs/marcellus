import Max.Generated.MaxArithClosureSource
import Max.Arithmetic.CubeProjectionAndThreeLogSchedule
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Aeneas Refinement for `crates/max-arith` `U384`, `S384`, and Closure Verifiers

Directly connects the Charon/Aeneas-extracted `#![no_std]` Rust functions in
`Max.Generated.MaxArithClosureSource` to the `Complex`-free mathematical theorems in
`Max.Arithmetic.CubeProjectionAndThreeLogSchedule`:

1. **Exact `Nat` Semantics of Extracted Rust `U384` (`wide_uint.U384`):**
   - `u384_from_u64_spec`, `u384_from_u128_spec`, `u384_is_zero_spec`, `u384_cmp_spec`,
   - `u384_checked_add_spec`, `u384_checked_sub_spec`, `u384_checked_mul_u64_spec`,
   - `u384_checked_mul_spec` (complete column-factored `mul_col1..5` + `has_hi_mul_overflow_u384`
     exact iff `none ↔ 2^384 ≤ x * y` and `some p → p = x * y`),
   - `u384_bit_spec` and `bit_len_u384_spec` (`u384Val x < 2 ^ bits.val`, `bits.val ≤ 384`).
2. **Exact `Int` Semantics of Extracted Rust `S384` (`wide_uint.S384`), `dot3_eq_zero_s384`, `gcd_u128`:**
   - `s384_new_spec`, `abs_i128_to_u128_spec`, `s384_from_i128_spec`,
   - `s384_checked_mul_spec`, `s384_checked_add_spec`, `dot3_eq_zero_s384_spec`, `gcd_u128_spec`.
3. **End-to-End Soundness of Extracted Rust `verify_short_relation_height_transfer`:**
   - `rust_verify_short_relation_height_transfer_sound`: whenever the extracted Rust verifier
     returns `CertVerdict.Accept verified`, exact `ℤ` orthogonality `a · c = 0`, primitivity of `a`,
     nondegeneracy `(c_0, c_1) ≠ (0, 0)`, exact `short_relation_power_identity`, and exact
     `double_pivot_height_transfer` hold for every `RealLogSpec S` and nonzero rational bases.
4. **End-to-End Soundness of Extracted Rust `verify_five_prime_r4_closure_budget`:**
   - `realLogSpec_L2_lt_693148`: proves `S.L 2 < 693148 / 10^6` for every `RealLogSpec S`
     via 20 exact truncated rational squarings (zero `Complex`, zero extra axioms).
   - `rust_verify_five_prime_r4_closure_budget_sound`: whenever the extracted Rust verifier
     returns `CertVerdict.Accept verified`, for every `RealLogSpec S` and every solution
     `(a, b, c, d, e)` satisfying the four `r = 4` `p`-adic valuation caps in `w` and the
     archimedean bound `11^e ≤ 2^a 3^b + 5^c 7^d`, both `e ≤ w.e_cap * (S.L M)^4` (on `M ≥ min_m`)
     and the global bound `M < u384Val w.ceiling_t` hold unconditionally.
-/

namespace Max.Arithmetic.MaxArithClosureRefinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
set_option exponentiation.threshold 1024

/-! ## Section 1: Exact `Nat` Semantics of Extracted Rust `U384` -/

private lemma bind_pair_ok {α β γ : Type} {a : α} {b : β} {f : α → β → Result γ} :
    (do let (x, y) ← ok (a, b); f x y) = f a b := rfl

private lemma uscalar_eq_iff {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private lemma u64_val_lt (x : U64) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  simp only [UScalarTy.U64_numBits_eq] at h
  exact h

private lemma u128_val_lt (x : U128) : x.val < 2 ^ 128 := by
  have h := x.hBounds
  simp only [UScalarTy.U128_numBits_eq] at h
  exact h

/-- The `i`-th 64-bit limb of an extracted `U384` array as a natural number. -/
def u384Limb (x : wide_uint.U384) (i : Nat) : Nat :=
  (x.val[i]?.getD 0#u64).val

/-- Exact unsigned integer value of an extracted `U384` in `[0, 2^384)`. -/
def u384Val (x : wide_uint.U384) : Nat :=
  u384Limb x 0 +
  2 ^ 64 * u384Limb x 1 +
  2 ^ 128 * u384Limb x 2 +
  2 ^ 192 * u384Limb x 3 +
  2 ^ 256 * u384Limb x 4 +
  2 ^ 320 * u384Limb x 5

private lemma u384_index_ok (x : wide_uint.U384) (i : Usize) (hi : i.val < 6) :
    Array.index_usize x i = ok (x.val[i.val]?.getD 0#u64) := by
  have hlen : i.val < x.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private lemma u384Limb_lt (x : wide_uint.U384) (i : Nat) : u384Limb x i < 2 ^ 64 :=
  u64_val_lt _

theorem u384Val_lt (x : wide_uint.U384) : u384Val x < 2 ^ 384 := by
  have h0 := u384Limb_lt x 0
  have h1 := u384Limb_lt x 1
  have h2 := u384Limb_lt x 2
  have h3 := u384Limb_lt x 3
  have h4 := u384Limb_lt x 4
  have h5 := u384Limb_lt x 5
  unfold u384Val
  omega

private lemma u384Val_make (w0 w1 w2 w3 w4 w5 : U64) :
    u384Val (Array.make 6#usize [w0, w1, w2, w3, w4, w5]) =
      w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val +
      2 ^ 192 * w3.val + 2 ^ 256 * w4.val + 2 ^ 320 * w5.val := by
  simp [u384Val, u384Limb, Array.make]

private lemma u64_cast_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have h := u64_val_lt x
  simp only [UScalarTy.U128_numBits_eq]
  omega

private lemma u128_cast_u64_val (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq]
  simp [UScalarTy.U64_numBits_eq]

private lemma u128_shr64_spec (x : U128) :
    ∃ z : U128, (x >>> 64#i32) = ok z ∧ z.val = x.val / 2 ^ 64 := by
  obtain ⟨z, hz, hval, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hval]
  simp [Nat.shiftRight_eq_div_pow]

private lemma bv_or_eq_zero_iff {n : Nat} (a b : BitVec n) :
    (a ||| b).toNat = 0 ↔ a.toNat = 0 ∧ b.toNat = 0 := by
  constructor
  · intro h
    have h0 : a ||| b = 0#n := BitVec.eq_of_toNat_eq (by simpa using h)
    have ha : a = 0#n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hb := congrArg (fun v => v.getLsbD i) h0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
      cases h' : a.getLsbD i <;> simp_all
    have hb : b = 0#n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hb' := congrArg (fun v => v.getLsbD i) h0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb'
      cases h' : b.getLsbD i <;> simp_all
    exact ⟨by simp [ha], by simp [hb]⟩
  · rintro ⟨ha, hb⟩
    have ha0 : a = 0#n := BitVec.eq_of_toNat_eq (by simpa using ha)
    have hb0 : b = 0#n := BitVec.eq_of_toNat_eq (by simpa using hb)
    simp [ha0, hb0]

private lemma u64_or_val_eq_zero_iff (a b : U64) :
    (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  change (a.bv ||| b.bv).toNat = 0 ↔ a.bv.toNat = 0 ∧ b.bv.toNat = 0
  exact bv_or_eq_zero_iff a.bv b.bv

private lemma u8_or_val_eq_zero_iff (a b : U8) :
    (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by
  change (a.bv ||| b.bv).toNat = 0 ↔ a.bv.toNat = 0 ∧ b.bv.toNat = 0
  exact bv_or_eq_zero_iff a.bv b.bv

theorem u384_ZERO_val : u384Val wide_uint.U384.ZERO = 0 := by
  unfold u384Val u384Limb wide_uint.U384.ZERO
  simp [Array.repeat]

theorem u384_from_u64_spec (v : U64) :
    ∃ u : wide_uint.U384, wide_uint.U384.from_u64 v = ok u ∧ u384Val u = v.val := by
  refine ⟨Array.make 6#usize [v, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64], rfl, ?_⟩
  rw [u384Val_make]
  simp

theorem u384_from_u128_spec (v : U128) :
    ∃ u : wide_uint.U384, wide_uint.U384.from_u128 v = ok u ∧ u384Val u = v.val := by
  obtain ⟨hi128, hshr, hhi⟩ := u128_shr64_spec v
  refine ⟨Array.make 6#usize [UScalar.cast .U64 v, UScalar.cast .U64 hi128,
      0#u64, 0#u64, 0#u64, 0#u64], ?_, ?_⟩
  · simp [wide_uint.U384.from_u128, lift, hshr, bind_tc_ok]
  · rw [u384Val_make, u128_cast_u64_val, u128_cast_u64_val, hhi]
    have hv := u128_val_lt v
    have hq : v.val / 2 ^ 64 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hq]
    simp only [UScalar.ofNatCore_val_eq, mul_zero, add_zero]
    omega

theorem u384_is_zero_spec (x : wide_uint.U384) :
    wide_uint.U384.is_zero x = ok (decide (u384Val x = 0)) := by
  simp only [wide_uint.U384.is_zero,
    u384_index_ok x 0#usize (by decide),
    u384_index_ok x 1#usize (by decide),
    u384_index_ok x 2#usize (by decide),
    u384_index_ok x 3#usize (by decide),
    u384_index_ok x 4#usize (by decide),
    u384_index_ok x 5#usize (by decide),
    lift, bind_tc_ok]
  congr 1
  simp only [decide_eq_decide, uscalar_eq_iff, UScalar.ofNatCore_val_eq, u64_or_val_eq_zero_iff]
  change ((((u384Limb x 0 = 0 ∧ u384Limb x 1 = 0) ∧ u384Limb x 2 = 0) ∧
    u384Limb x 3 = 0) ∧ u384Limb x 4 = 0) ∧ u384Limb x 5 = 0 ↔ u384Val x = 0
  unfold u384Val
  omega

private lemma i8_cmp_neg1 {a b : Nat} (hlt : a < b) :
    ((-1)#i8 = (-1)#i8 ↔ a < b) ∧ ((-1)#i8 = 0#i8 ↔ a = b) ∧ ((-1)#i8 = 1#i8 ↔ b < a) ∧
    ((-1)#i8 < 0#i8 ↔ a < b) ∧ ((-1)#i8 > 0#i8 ↔ b < a) ∧ ((-1)#i8 ≥ 0#i8 ↔ b ≤ a) := by
  refine ⟨by simp [hlt], ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro _; · exact hlt
    · decide
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega

private lemma i8_cmp_pos1 {a b : Nat} (hgt : b < a) :
    ((1)#i8 = (-1)#i8 ↔ a < b) ∧ ((1)#i8 = 0#i8 ↔ a = b) ∧ ((1)#i8 = 1#i8 ↔ b < a) ∧
    ((1)#i8 < 0#i8 ↔ a < b) ∧ ((1)#i8 > 0#i8 ↔ b < a) ∧ ((1)#i8 ≥ 0#i8 ↔ b ≤ a) := by
  refine ⟨?_, ?_, by simp [hgt], ?_, ?_, ?_⟩
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro _; · exact hgt
    · decide
  · constructor <;> intro _; · omega
    · decide

private lemma i8_cmp_zero {a b : Nat} (heq : a = b) :
    ((0)#i8 = (-1)#i8 ↔ a < b) ∧ ((0)#i8 = 0#i8 ↔ a = b) ∧ ((0)#i8 = 1#i8 ↔ b < a) ∧
    ((0)#i8 < 0#i8 ↔ a < b) ∧ ((0)#i8 > 0#i8 ↔ b < a) ∧ ((0)#i8 ≥ 0#i8 ↔ b ≤ a) := by
  refine ⟨?_, by simp [heq], ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · constructor <;> intro _; · omega
    · decide

theorem u384_cmp_spec (x y : wide_uint.U384) :
    ∃ ord : I8, wide_uint.U384.cmp_u384 x y = ok ord ∧
      (ord = (-1)#i8 ↔ u384Val x < u384Val y) ∧
      (ord = 0#i8 ↔ u384Val x = u384Val y) ∧
      (ord = 1#i8 ↔ u384Val y < u384Val x) ∧
      (ord < 0#i8 ↔ u384Val x < u384Val y) ∧
      (ord > 0#i8 ↔ u384Val y < u384Val x) ∧
      (ord ≥ 0#i8 ↔ u384Val y ≤ u384Val x) := by
  have hx0 := u384Limb_lt x 0; have hy0 := u384Limb_lt y 0
  have hx1 := u384Limb_lt x 1; have hy1 := u384Limb_lt y 1
  have hx2 := u384Limb_lt x 2; have hy2 := u384Limb_lt y 2
  have hx3 := u384Limb_lt x 3; have hy3 := u384Limb_lt y 3
  have hx4 := u384Limb_lt x 4; have hy4 := u384Limb_lt y 4
  have hx5 := u384Limb_lt x 5; have hy5 := u384Limb_lt y 5
  simp only [wide_uint.U384.cmp_u384,
    u384_index_ok x 5#usize (by decide), u384_index_ok y 5#usize (by decide),
    u384_index_ok x 4#usize (by decide), u384_index_ok y 4#usize (by decide),
    u384_index_ok x 3#usize (by decide), u384_index_ok y 3#usize (by decide),
    u384_index_ok x 2#usize (by decide), u384_index_ok y 2#usize (by decide),
    u384_index_ok x 1#usize (by decide), u384_index_ok y 1#usize (by decide),
    u384_index_ok x 0#usize (by decide), u384_index_ok y 0#usize (by decide),
    bind_tc_ok]
  simp only [bne_iff_ne, ne_eq, uscalar_eq_iff, UScalar.lt_equiv]
  change ∃ ord : I8,
    (if ¬ u384Limb x 5 = u384Limb y 5 then
      if u384Limb x 5 < u384Limb y 5 then ok (-1)#i8 else ok 1#i8
    else if ¬ u384Limb x 4 = u384Limb y 4 then
      if u384Limb x 4 < u384Limb y 4 then ok (-1)#i8 else ok 1#i8
    else if ¬ u384Limb x 3 = u384Limb y 3 then
      if u384Limb x 3 < u384Limb y 3 then ok (-1)#i8 else ok 1#i8
    else if ¬ u384Limb x 2 = u384Limb y 2 then
      if u384Limb x 2 < u384Limb y 2 then ok (-1)#i8 else ok 1#i8
    else if ¬ u384Limb x 1 = u384Limb y 1 then
      if u384Limb x 1 < u384Limb y 1 then ok (-1)#i8 else ok 1#i8
    else if ¬ u384Limb x 0 = u384Limb y 0 then
      if u384Limb x 0 < u384Limb y 0 then ok (-1)#i8 else ok 1#i8
    else ok 0#i8) = ok ord ∧ _
  unfold u384Val
  by_cases h5 : u384Limb x 5 = u384Limb y 5
  · rw [if_neg (not_not.mpr h5)]
    by_cases h4 : u384Limb x 4 = u384Limb y 4
    · rw [if_neg (not_not.mpr h4)]
      by_cases h3 : u384Limb x 3 = u384Limb y 3
      · rw [if_neg (not_not.mpr h3)]
        by_cases h2 : u384Limb x 2 = u384Limb y 2
        · rw [if_neg (not_not.mpr h2)]
          by_cases h1 : u384Limb x 1 = u384Limb y 1
          · rw [if_neg (not_not.mpr h1)]
            by_cases h0 : u384Limb x 0 = u384Limb y 0
            · rw [if_neg (not_not.mpr h0)]
              exact ⟨0#i8, rfl, i8_cmp_zero (by omega)⟩
            · rw [if_pos h0]
              by_cases hlt : u384Limb x 0 < u384Limb y 0
              · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
              · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩
          · rw [if_pos h1]
            by_cases hlt : u384Limb x 1 < u384Limb y 1
            · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
            · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩
        · rw [if_pos h2]
          by_cases hlt : u384Limb x 2 < u384Limb y 2
          · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
          · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩
      · rw [if_pos h3]
        by_cases hlt : u384Limb x 3 < u384Limb y 3
        · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
        · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩
    · rw [if_pos h4]
      by_cases hlt : u384Limb x 4 < u384Limb y 4
      · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
      · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩
  · rw [if_pos h5]
    by_cases hlt : u384Limb x 5 < u384Limb y 5
    · rw [if_pos hlt]; exact ⟨(-1)#i8, rfl, i8_cmp_neg1 (by omega)⟩
    · rw [if_neg hlt]; exact ⟨1#i8, rfl, i8_cmp_pos1 (by omega)⟩

private lemma u128_add_ok (a b : U128) (h : a.val + b.val ≤ U128.max) :
    ∃ z : U128, a + b = ok z ∧ z.val = a.val + b.val :=
  spec_imp_exists (U128.add_spec h)

private lemma u128_mul_ok (a b : U128) (h : a.val * b.val ≤ U128.max) :
    ∃ z : U128, a * b = ok z ∧ z.val = a.val * b.val :=
  spec_imp_exists (U128.mul_spec h)

private lemma u128_sub_ok (a b : U128) (h : b.val ≤ a.val) :
    ∃ z : U128, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hval, _⟩ := spec_imp_exists (U128.sub_spec h)
  exact ⟨z, hz, hval⟩

theorem u384_checked_add_spec (x y : wide_uint.U384) :
    ∃ out : Option wide_uint.U384, wide_uint.U384.checked_add x y = ok out ∧
      (∀ s, out = some s → u384Val s = u384Val x + u384Val y) ∧
      (out = none ↔ 2 ^ 384 ≤ u384Val x + u384Val y) := by
  have hx0 := u384Limb_lt x 0; have hy0 := u384Limb_lt y 0
  have hx1 := u384Limb_lt x 1; have hy1 := u384Limb_lt y 1
  have hx2 := u384Limb_lt x 2; have hy2 := u384Limb_lt y 2
  have hx3 := u384Limb_lt x 3; have hy3 := u384Limb_lt y 3
  have hx4 := u384Limb_lt x 4; have hy4 := u384Limb_lt y 4
  have hx5 := u384Limb_lt x 5; have hy5 := u384Limb_lt y 5
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  let ax (k : Nat) := UScalar.cast .U128 (x.val[k]?.getD 0#u64)
  let ay (k : Nat) := UScalar.cast .U128 (y.val[k]?.getD 0#u64)
  have hax : ∀ k, (ax k).val = u384Limb x k := fun k => u64_cast_u128_val _
  have hay : ∀ k, (ay k).val = u384Limb y k := fun k => u64_cast_u128_val _
  obtain ⟨s0, hs0, hs0v⟩ := u128_add_ok (ax 0) (ay 0) (by rw [hax, hay, hmax]; omega)
  obtain ⟨c0, hc0, hc0v⟩ := u128_shr64_spec s0
  obtain ⟨t1, ht1, ht1v⟩ := u128_add_ok (ax 1) (ay 1) (by rw [hax, hay, hmax]; omega)
  obtain ⟨s1, hs1, hs1v⟩ := u128_add_ok t1 c0 (by rw [ht1v, hc0v, hs0v, hax, hay, hax, hay, hmax]; omega)
  obtain ⟨c1, hc1, hc1v⟩ := u128_shr64_spec s1
  obtain ⟨t2, ht2, ht2v⟩ := u128_add_ok (ax 2) (ay 2) (by rw [hax, hay, hmax]; omega)
  obtain ⟨s2, hs2, hs2v⟩ := u128_add_ok t2 c1 (by rw [ht2v, hc1v, hs1v, ht1v, hc0v, hs0v, hax, hay, hax, hay, hax, hay, hmax]; omega)
  obtain ⟨c2, hc2, hc2v⟩ := u128_shr64_spec s2
  obtain ⟨t3, ht3, ht3v⟩ := u128_add_ok (ax 3) (ay 3) (by rw [hax, hay, hmax]; omega)
  obtain ⟨s3, hs3, hs3v⟩ := u128_add_ok t3 c2 (by rw [ht3v, hc2v, hs2v, ht2v, hc1v, hs1v, ht1v, hc0v, hs0v, hax, hay, hax, hay, hax, hay, hax, hay, hmax]; omega)
  obtain ⟨c3, hc3, hc3v⟩ := u128_shr64_spec s3
  obtain ⟨t4, ht4, ht4v⟩ := u128_add_ok (ax 4) (ay 4) (by rw [hax, hay, hmax]; omega)
  obtain ⟨s4, hs4, hs4v⟩ := u128_add_ok t4 c3 (by rw [ht4v, hc3v, hs3v, ht3v, hc2v, hs2v, ht2v, hc1v, hs1v, ht1v, hc0v, hs0v, hax, hay, hax, hay, hax, hay, hax, hay, hax, hay, hmax]; omega)
  obtain ⟨c4, hc4, hc4v⟩ := u128_shr64_spec s4
  obtain ⟨t5, ht5, ht5v⟩ := u128_add_ok (ax 5) (ay 5) (by rw [hax, hay, hmax]; omega)
  obtain ⟨s5, hs5, hs5v⟩ := u128_add_ok t5 c4 (by rw [ht5v, hc4v, hs4v, ht4v, hc3v, hs3v, ht3v, hc2v, hs2v, ht2v, hc1v, hs1v, ht1v, hc0v, hs0v, hax, hay, hax, hay, hax, hay, hax, hay, hax, hay, hax, hay, hmax]; omega)
  obtain ⟨c5, hc5, hc5v⟩ := u128_shr64_spec s5
  have hsum :
      (s0.val % 2 ^ 64) + 2 ^ 64 * (s1.val % 2 ^ 64) + 2 ^ 128 * (s2.val % 2 ^ 64) +
      2 ^ 192 * (s3.val % 2 ^ 64) + 2 ^ 256 * (s4.val % 2 ^ 64) + 2 ^ 320 * (s5.val % 2 ^ 64) +
      2 ^ 384 * c5.val = u384Val x + u384Val y := by
    unfold u384Val
    rw [hc5v, hs5v, ht5v, hc4v, hs4v, ht4v, hc3v, hs3v, ht3v, hc2v, hs2v, ht2v, hc1v, hs1v, ht1v,
      hc0v, hs0v, hax, hay, hax, hay, hax, hay, hax, hay, hax, hay, hax, hay]
    omega
  have hbody : wide_uint.U384.checked_add x y =
      if c5 != 0#u128 then ok none
      else ok (some (Array.make 6#usize
        [UScalar.cast .U64 s0, UScalar.cast .U64 s1, UScalar.cast .U64 s2,
         UScalar.cast .U64 s3, UScalar.cast .U64 s4, UScalar.cast .U64 s5])) := by
    simp only [wide_uint.U384.checked_add,
      u384_index_ok x 0#usize (by decide), u384_index_ok y 0#usize (by decide),
      u384_index_ok x 1#usize (by decide), u384_index_ok y 1#usize (by decide),
      u384_index_ok x 2#usize (by decide), u384_index_ok y 2#usize (by decide),
      u384_index_ok x 3#usize (by decide), u384_index_ok y 3#usize (by decide),
      u384_index_ok x 4#usize (by decide), u384_index_ok y 4#usize (by decide),
      u384_index_ok x 5#usize (by decide), u384_index_ok y 5#usize (by decide),
      lift, bind_tc_ok]
    change (do
      let s0' ← ax 0 + ay 0
      let c0' ← s0' >>> 64#i32
      let t1' ← ax 1 + ay 1
      let s1' ← t1' + c0'
      let c1' ← s1' >>> 64#i32
      let t2' ← ax 2 + ay 2
      let s2' ← t2' + c1'
      let c2' ← s2' >>> 64#i32
      let t3' ← ax 3 + ay 3
      let s3' ← t3' + c2'
      let c3' ← s3' >>> 64#i32
      let t4' ← ax 4 + ay 4
      let s4' ← t4' + c3'
      let c4' ← s4' >>> 64#i32
      let t5' ← ax 5 + ay 5
      let s5' ← t5' + c4'
      let c5' ← s5' >>> 64#i32
      if c5' != 0#u128 then ok none
      else ok (some (Array.make 6#usize
        [UScalar.cast .U64 s0', UScalar.cast .U64 s1', UScalar.cast .U64 s2',
         UScalar.cast .U64 s3', UScalar.cast .U64 s4', UScalar.cast .U64 s5']))) = _
    simp only [hs0, hc0, ht1, hs1, hc1, ht2, hs2, hc2, ht3, hs3, hc3, ht4, hs4, hc4, ht5, hs5, hc5,
      bind_tc_ok]
  by_cases hov : c5.val = 0
  · have hc5z : (c5 != 0#u128) = false := by
      simp [uscalar_eq_iff, hov]
    refine ⟨some (Array.make 6#usize
        [UScalar.cast .U64 s0, UScalar.cast .U64 s1, UScalar.cast .U64 s2,
         UScalar.cast .U64 s3, UScalar.cast .U64 s4, UScalar.cast .U64 s5]),
      by rw [hbody, hc5z]; rfl, ?_, ?_⟩
    · intro s hs
      cases hs
      rw [u384Val_make, u128_cast_u64_val, u128_cast_u64_val, u128_cast_u64_val,
        u128_cast_u64_val, u128_cast_u64_val, u128_cast_u64_val]
      omega
    · simp only [reduceCtorEq, false_iff, not_le]
      omega
  · have hc5nz : (c5 != 0#u128) = true := by
      simp [bne_iff_ne, hov]
    refine ⟨none, by rw [hbody, hc5nz]; rfl, (by intro s hs; cases hs), (by simp; omega)⟩

private lemma sub_limb_spec (a b : U64) (br : U128) (hbr : br.val ≤ 1) :
    ∃ (w : U64) (br' : U128), wide_uint.sub_limb a b br = ok (w, br') ∧
      br'.val ≤ 1 ∧ w.val + b.val + br.val = a.val + 2 ^ 64 * br'.val := by
  have ha := u64_val_lt a
  have hb := u64_val_lt b
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  obtain ⟨base, hbase, hbasev, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec 1#u128 64#i32 (by decide) (by decide))
  have hbase_val : base.val = 2 ^ 64 := by
    rw [hbasev]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  let lhs := UScalar.cast .U128 a
  let b128 := UScalar.cast .U128 b
  have hlhs : lhs.val = a.val := u64_cast_u128_val a
  have hb128 : b128.val = b.val := u64_cast_u128_val b
  obtain ⟨rhs, hrhs, hrhsv⟩ := u128_add_ok b128 br (by rw [hb128, hmax]; omega)
  by_cases hge : rhs.val ≤ lhs.val
  · obtain ⟨d, hd, hdv⟩ := u128_sub_ok lhs rhs hge
    refine ⟨UScalar.cast .U64 d, 0#u128, ?_, by decide, ?_⟩
    · simp only [wide_uint.sub_limb, hbase, lift, bind_tc_ok]
      change (do
        let rhs' ← b128 + br
        if lhs ≥ rhs' then do
          let d' ← lhs - rhs'
          ok (UScalar.cast .U64 d', 0#u128)
        else do
          let t ← base + lhs
          let d' ← t - rhs'
          ok (UScalar.cast .U64 d', 1#u128)) = _
      have hge' : (lhs ≥ rhs) := by simpa [ge_iff_le, UScalar.le_equiv] using hge
      simp only [hrhs, hge', if_true, hd, bind_tc_ok]
    · rw [u128_cast_u64_val, hdv, hlhs, hrhsv, hb128]
      have hdlt : a.val - (b.val + br.val) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hdlt]
      simp only [UScalar.ofNatCore_val_eq, mul_zero, add_zero]
      omega
  · obtain ⟨t, ht, htv⟩ := u128_add_ok base lhs (by rw [hbase_val, hlhs, hmax]; omega)
    obtain ⟨d, hd, hdv⟩ := u128_sub_ok t rhs (by rw [htv, hbase_val, hlhs, hrhsv, hb128]; omega)
    refine ⟨UScalar.cast .U64 d, 1#u128, ?_, by decide, ?_⟩
    · simp only [wide_uint.sub_limb, hbase, lift, bind_tc_ok]
      change (do
        let rhs' ← b128 + br
        if lhs ≥ rhs' then do
          let d' ← lhs - rhs'
          ok (UScalar.cast .U64 d', 0#u128)
        else do
          let t' ← base + lhs
          let d' ← t' - rhs'
          ok (UScalar.cast .U64 d', 1#u128)) = _
      have hge' : ¬ (lhs ≥ rhs) := by simpa [ge_iff_le, UScalar.le_equiv] using hge
      simp only [hrhs, hge', if_false, ht, hd, bind_tc_ok]
    · rw [u128_cast_u64_val, hdv, htv, hbase_val, hlhs, hrhsv, hb128]
      have hdlt : 2 ^ 64 + a.val - (b.val + br.val) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hdlt]
      simp only [UScalar.ofNatCore_val_eq, mul_one]
      omega

theorem u384_checked_sub_spec (x y : wide_uint.U384) :
    ∃ out : Option wide_uint.U384, wide_uint.U384.checked_sub x y = ok out ∧
      (∀ d, out = some d → u384Val y ≤ u384Val x ∧ u384Val d + u384Val y = u384Val x) ∧
      (out = none ↔ u384Val x < u384Val y) := by
  obtain ⟨w0, br0, h0, hbr0, he0⟩ := sub_limb_spec (x.val[0]?.getD 0#u64) (y.val[0]?.getD 0#u64) 0#u128 (by decide)
  obtain ⟨w1, br1, h1, hbr1, he1⟩ := sub_limb_spec (x.val[1]?.getD 0#u64) (y.val[1]?.getD 0#u64) br0 hbr0
  obtain ⟨w2, br2, h2, hbr2, he2⟩ := sub_limb_spec (x.val[2]?.getD 0#u64) (y.val[2]?.getD 0#u64) br1 hbr1
  obtain ⟨w3, br3, h3, hbr3, he3⟩ := sub_limb_spec (x.val[3]?.getD 0#u64) (y.val[3]?.getD 0#u64) br2 hbr2
  obtain ⟨w4, br4, h4, hbr4, he4⟩ := sub_limb_spec (x.val[4]?.getD 0#u64) (y.val[4]?.getD 0#u64) br3 hbr3
  obtain ⟨w5, br5, h5, hbr5, he5⟩ := sub_limb_spec (x.val[5]?.getD 0#u64) (y.val[5]?.getD 0#u64) br4 hbr4
  have htot :
      (w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val + 2 ^ 256 * w4.val + 2 ^ 320 * w5.val) +
      u384Val y = u384Val x + 2 ^ 384 * br5.val := by
    unfold u384Val u384Limb
    simp only [UScalar.ofNatCore_val_eq] at he0
    omega
  have hw_lt : w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val +
      2 ^ 256 * w4.val + 2 ^ 320 * w5.val < 2 ^ 384 := by
    have h0' := u64_val_lt w0; have h1' := u64_val_lt w1; have h2' := u64_val_lt w2
    have h3' := u64_val_lt w3; have h4' := u64_val_lt w4; have h5' := u64_val_lt w5
    omega
  have hbody : wide_uint.U384.checked_sub x y =
      if br5 != 0#u128 then ok none
      else ok (some (Array.make 6#usize [w0, w1, w2, w3, w4, w5])) := by
    simp only [wide_uint.U384.checked_sub,
      u384_index_ok x 0#usize (by decide), u384_index_ok y 0#usize (by decide),
      u384_index_ok x 1#usize (by decide), u384_index_ok y 1#usize (by decide),
      u384_index_ok x 2#usize (by decide), u384_index_ok y 2#usize (by decide),
      u384_index_ok x 3#usize (by decide), u384_index_ok y 3#usize (by decide),
      u384_index_ok x 4#usize (by decide), u384_index_ok y 4#usize (by decide),
      u384_index_ok x 5#usize (by decide), u384_index_ok y 5#usize (by decide),
      UScalar.ofNatCore_val_eq, bind_tc_ok]
    rw [h0, bind_pair_ok, h1, bind_pair_ok, h2, bind_pair_ok,
      h3, bind_pair_ok, h4, bind_pair_ok, h5, bind_pair_ok]
  by_cases hbz : br5.val = 0
  · have hflag : (br5 != 0#u128) = false := by
      simp [uscalar_eq_iff, hbz]
    refine ⟨some (Array.make 6#usize [w0, w1, w2, w3, w4, w5]), by rw [hbody, hflag]; rfl, ?_, ?_⟩
    · intro d hd; cases hd; rw [u384Val_make]; omega
    · simp only [reduceCtorEq, false_iff, not_lt]; omega
  · have hflag : (br5 != 0#u128) = true := by
      simp [bne_iff_ne, hbz]
    refine ⟨none, by rw [hbody, hflag]; rfl, (by intro d hd; cases hd), (by simp; omega)⟩

theorem u384_checked_mul_u64_spec (x : wide_uint.U384) (r : U64) :
    ∃ out : Option wide_uint.U384, wide_uint.U384.checked_mul_u64 x r = ok out ∧
      (∀ p, out = some p → u384Val p = u384Val x * r.val) ∧
      (out = none ↔ 2 ^ 384 ≤ u384Val x * r.val) := by
  have hx0 := u384Limb_lt x 0; have hx1 := u384Limb_lt x 1
  have hx2 := u384Limb_lt x 2; have hx3 := u384Limb_lt x 3
  have hx4 := u384Limb_lt x 4; have hx5 := u384Limb_lt x 5
  have hr := u64_val_lt r
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  have hprod_lt : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    fun a b ha hb => Nat.mul_le_mul (by omega) (by omega)
  let r128 := UScalar.cast .U128 r
  let ax (k : Nat) := UScalar.cast .U128 (x.val[k]?.getD 0#u64)
  have hr128 : r128.val = r.val := u64_cast_u128_val r
  have hax : ∀ k, (ax k).val = u384Limb x k := fun k => u64_cast_u128_val _
  have hstep : ∀ (a : U128) (c : Nat), a.val < 2 ^ 64 → c < 2 ^ 64 → a.val * r128.val + c ≤ U128.max := by
    intro a c ha hc
    have h1 := hprod_lt a.val r128.val ha (by rw [hr128]; exact hr)
    rw [hmax]; omega
  obtain ⟨p0, hp0, hp0v⟩ := u128_mul_ok (ax 0) r128 (by have := hstep (ax 0) 0 (by rw [hax]; exact hx0) (by decide); omega)
  obtain ⟨c0, hc0, hc0v⟩ := u128_shr64_spec p0
  have hc0lt : c0.val < 2 ^ 64 := by
    have := hprod_lt (u384Limb x 0) r.val hx0 hr
    rw [hc0v, hp0v, hax, hr128]; omega
  obtain ⟨m1, hm1, hm1v⟩ := u128_mul_ok (ax 1) r128 (by have := hstep (ax 1) 0 (by rw [hax]; exact hx1) (by decide); omega)
  obtain ⟨p1, hp1, hp1v⟩ := u128_add_ok m1 c0 (by rw [hm1v]; exact hstep (ax 1) c0.val (by rw [hax]; exact hx1) hc0lt)
  obtain ⟨c1, hc1, hc1v⟩ := u128_shr64_spec p1
  have hc1lt : c1.val < 2 ^ 64 := by
    have := hprod_lt (u384Limb x 1) r.val hx1 hr
    rw [hc1v, hp1v, hm1v, hax, hr128]; omega
  obtain ⟨m2, hm2, hm2v⟩ := u128_mul_ok (ax 2) r128 (by have := hstep (ax 2) 0 (by rw [hax]; exact hx2) (by decide); omega)
  obtain ⟨p2, hp2, hp2v⟩ := u128_add_ok m2 c1 (by rw [hm2v]; exact hstep (ax 2) c1.val (by rw [hax]; exact hx2) hc1lt)
  obtain ⟨c2, hc2, hc2v⟩ := u128_shr64_spec p2
  have hc2lt : c2.val < 2 ^ 64 := by
    have := hprod_lt (u384Limb x 2) r.val hx2 hr
    rw [hc2v, hp2v, hm2v, hax, hr128]; omega
  obtain ⟨m3, hm3, hm3v⟩ := u128_mul_ok (ax 3) r128 (by have := hstep (ax 3) 0 (by rw [hax]; exact hx3) (by decide); omega)
  obtain ⟨p3, hp3, hp3v⟩ := u128_add_ok m3 c2 (by rw [hm3v]; exact hstep (ax 3) c2.val (by rw [hax]; exact hx3) hc2lt)
  obtain ⟨c3, hc3, hc3v⟩ := u128_shr64_spec p3
  have hc3lt : c3.val < 2 ^ 64 := by
    have := hprod_lt (u384Limb x 3) r.val hx3 hr
    rw [hc3v, hp3v, hm3v, hax, hr128]; omega
  obtain ⟨m4, hm4, hm4v⟩ := u128_mul_ok (ax 4) r128 (by have := hstep (ax 4) 0 (by rw [hax]; exact hx4) (by decide); omega)
  obtain ⟨p4, hp4, hp4v⟩ := u128_add_ok m4 c3 (by rw [hm4v]; exact hstep (ax 4) c3.val (by rw [hax]; exact hx4) hc3lt)
  obtain ⟨c4, hc4, hc4v⟩ := u128_shr64_spec p4
  have hc4lt : c4.val < 2 ^ 64 := by
    have := hprod_lt (u384Limb x 4) r.val hx4 hr
    rw [hc4v, hp4v, hm4v, hax, hr128]; omega
  obtain ⟨m5, hm5, hm5v⟩ := u128_mul_ok (ax 5) r128 (by have := hstep (ax 5) 0 (by rw [hax]; exact hx5) (by decide); omega)
  obtain ⟨p5, hp5, hp5v⟩ := u128_add_ok m5 c4 (by rw [hm5v]; exact hstep (ax 5) c4.val (by rw [hax]; exact hx5) hc4lt)
  obtain ⟨c5, hc5, hc5v⟩ := u128_shr64_spec p5
  have htot :
      (p0.val % 2 ^ 64) + 2 ^ 64 * (p1.val % 2 ^ 64) + 2 ^ 128 * (p2.val % 2 ^ 64) +
      2 ^ 192 * (p3.val % 2 ^ 64) + 2 ^ 256 * (p4.val % 2 ^ 64) + 2 ^ 320 * (p5.val % 2 ^ 64) +
      2 ^ 384 * c5.val = u384Val x * r.val := by
    have hd0 : u384Limb x 0 * r.val = p0.val % 2 ^ 64 + 2 ^ 64 * c0.val := by
      rw [← hax 0, ← hr128, ← hp0v, hc0v]; exact (Nat.mod_add_div p0.val (2 ^ 64)).symm
    have hd1 : u384Limb x 1 * r.val + c0.val = p1.val % 2 ^ 64 + 2 ^ 64 * c1.val := by
      rw [← hax 1, ← hr128, ← hm1v, ← hp1v, hc1v]; exact (Nat.mod_add_div p1.val (2 ^ 64)).symm
    have hd2 : u384Limb x 2 * r.val + c1.val = p2.val % 2 ^ 64 + 2 ^ 64 * c2.val := by
      rw [← hax 2, ← hr128, ← hm2v, ← hp2v, hc2v]; exact (Nat.mod_add_div p2.val (2 ^ 64)).symm
    have hd3 : u384Limb x 3 * r.val + c2.val = p3.val % 2 ^ 64 + 2 ^ 64 * c3.val := by
      rw [← hax 3, ← hr128, ← hm3v, ← hp3v, hc3v]; exact (Nat.mod_add_div p3.val (2 ^ 64)).symm
    have hd4 : u384Limb x 4 * r.val + c3.val = p4.val % 2 ^ 64 + 2 ^ 64 * c4.val := by
      rw [← hax 4, ← hr128, ← hm4v, ← hp4v, hc4v]; exact (Nat.mod_add_div p4.val (2 ^ 64)).symm
    have hd5 : u384Limb x 5 * r.val + c4.val = p5.val % 2 ^ 64 + 2 ^ 64 * c5.val := by
      rw [← hax 5, ← hr128, ← hm5v, ← hp5v, hc5v]; exact (Nat.mod_add_div p5.val (2 ^ 64)).symm
    unfold u384Val
    simp only [Nat.add_mul, mul_assoc]
    linarith
  have hbody : wide_uint.U384.checked_mul_u64 x r =
      if c5 != 0#u128 then ok none
      else ok (some (Array.make 6#usize
        [UScalar.cast .U64 p0, UScalar.cast .U64 p1, UScalar.cast .U64 p2,
         UScalar.cast .U64 p3, UScalar.cast .U64 p4, UScalar.cast .U64 p5])) := by
    simp only [wide_uint.U384.checked_mul_u64,
      u384_index_ok x 0#usize (by decide), u384_index_ok x 1#usize (by decide),
      u384_index_ok x 2#usize (by decide), u384_index_ok x 3#usize (by decide),
      u384_index_ok x 4#usize (by decide), u384_index_ok x 5#usize (by decide),
      lift, bind_tc_ok]
    change (do
      let p0' ← ax 0 * r128
      let m1' ← ax 1 * r128
      let c0' ← p0' >>> 64#i32
      let p1' ← m1' + c0'
      let m2' ← ax 2 * r128
      let c1' ← p1' >>> 64#i32
      let p2' ← m2' + c1'
      let m3' ← ax 3 * r128
      let c2' ← p2' >>> 64#i32
      let p3' ← m3' + c2'
      let m4' ← ax 4 * r128
      let c3' ← p3' >>> 64#i32
      let p4' ← m4' + c3'
      let m5' ← ax 5 * r128
      let c4' ← p4' >>> 64#i32
      let p5' ← m5' + c4'
      let c5' ← p5' >>> 64#i32
      if c5' != 0#u128 then ok none
      else ok (some (Array.make 6#usize
        [UScalar.cast .U64 p0', UScalar.cast .U64 p1', UScalar.cast .U64 p2',
         UScalar.cast .U64 p3', UScalar.cast .U64 p4', UScalar.cast .U64 p5']))) = _
    simp only [hp0, hm1, hc0, hp1, hm2, hc1, hp2, hm3, hc2, hp3, hm4, hc3, hp4, hm5, hc4, hp5, hc5,
      bind_tc_ok]
  by_cases hcz : c5.val = 0
  · have hflag : (c5 != 0#u128) = false := by simp [uscalar_eq_iff, hcz]
    refine ⟨some (Array.make 6#usize
        [UScalar.cast .U64 p0, UScalar.cast .U64 p1, UScalar.cast .U64 p2,
         UScalar.cast .U64 p3, UScalar.cast .U64 p4, UScalar.cast .U64 p5]),
      by rw [hbody, hflag]; rfl, ?_, ?_⟩
    · intro p hp; cases hp
      rw [u384Val_make, u128_cast_u64_val, u128_cast_u64_val, u128_cast_u64_val,
        u128_cast_u64_val, u128_cast_u64_val, u128_cast_u64_val]
      omega
    · simp only [reduceCtorEq, false_iff, not_le]; omega
  · have hflag : (c5 != 0#u128) = true := by simp [bne_iff_ne, hcz]
    refine ⟨none, by rw [hbody, hflag]; rfl, (by intro p hp; cases hp), (by simp; omega)⟩

private lemma mul_col_add_spec (lo hi : U128) (x y : U64)
    (hlo : lo.val < 2 ^ 120) (hhi : hi.val < 2 ^ 120) :
    ∃ (lo' hi' : U128), wide_uint.mul_col_add lo hi x y = ok (lo', hi') ∧
      lo'.val < lo.val + 2 ^ 64 ∧
      hi'.val < hi.val + 2 ^ 64 ∧
      lo'.val + 2 ^ 64 * hi'.val = lo.val + 2 ^ 64 * hi.val + x.val * y.val := by
  have hx := u64_val_lt x
  have hy := u64_val_lt y
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  have hprod : x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  let x128 := UScalar.cast .U128 x
  let y128 := UScalar.cast .U128 y
  have hx128 : x128.val = x.val := u64_cast_u128_val x
  have hy128 : y128.val = y.val := u64_cast_u128_val y
  obtain ⟨p, hp, hpv⟩ := u128_mul_ok x128 y128 (by rw [hx128, hy128, hmax]; omega)
  let plo := UScalar.cast .U128 (UScalar.cast .U64 p)
  have hplov : plo.val = (x.val * y.val) % 2 ^ 64 := by
    rw [u64_cast_u128_val, u128_cast_u64_val, hpv, hx128, hy128]
  obtain ⟨lo', hlo', hlo'v⟩ := u128_add_ok lo plo (by rw [hplov, hmax]; omega)
  obtain ⟨phi, hphi, hphiv⟩ := u128_shr64_spec p
  have hphiv' : phi.val = (x.val * y.val) / 2 ^ 64 := by rw [hphiv, hpv, hx128, hy128]
  obtain ⟨hi', hhi', hhi'v⟩ := u128_add_ok hi phi (by rw [hphiv', hmax]; omega)
  refine ⟨lo', hi', ?_, by rw [hlo'v, hplov]; omega, by rw [hhi'v, hphiv']; omega, ?_⟩
  · simp only [wide_uint.mul_col_add, lift, bind_tc_ok]
    change (do
      let p' ← x128 * y128
      let lo'' ← lo + UScalar.cast .U128 (UScalar.cast .U64 p')
      let phi' ← p' >>> 64#i32
      let hi'' ← hi + phi'
      ok (lo'', hi'')) = _
    rw [hp, bind_tc_ok]
    change (do let lo'' ← lo + plo; let phi' ← p >>> 64#i32; let hi'' ← hi + phi'; ok (lo'', hi'')) = _
    rw [hlo', bind_tc_ok, hphi, bind_tc_ok, hhi', bind_tc_ok]
  · rw [hlo'v, hplov, hhi'v, hphiv']; omega

private lemma u64_mul_lt (x y : U64) : x.val * y.val < 2 ^ 128 := by
  calc x.val * y.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (u64_val_lt x) (u64_val_lt y)
    _ = 2 ^ 128 := by decide

private lemma mul_col1_spec (a b : wide_uint.U384) (carry : U128) (hc : carry.val < 2 ^ 70) :
    ∃ (w : U64) (c' : U128), wide_uint.mul_col1_u384 a b carry = ok (w, c') ∧
      c'.val < 2 ^ 70 ∧
      w.val + 2 ^ 64 * c'.val = carry.val + u384Limb a 0 * u384Limb b 1 + u384Limb a 1 * u384Limb b 0 := by
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  let lo0 := UScalar.cast .U128 (UScalar.cast .U64 carry)
  have hlo0 : lo0.val = carry.val % 2 ^ 64 := by rw [u64_cast_u128_val, u128_cast_u64_val]
  obtain ⟨hi0, hhi0, hhi0v⟩ := u128_shr64_spec carry
  have hlo0_lt : lo0.val < 2 ^ 64 := by rw [hlo0]; exact Nat.mod_lt _ (by decide)
  have hhi0_lt : hi0.val < 2 ^ 6 := by rw [hhi0v]; omega
  obtain ⟨lo1, hi1, h1, hlo1lt, hhi1lt, he1⟩ := mul_col_add_spec lo0 hi0
    (a.val[0]?.getD 0#u64) (b.val[1]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo2, hi2, h2, hlo2lt, hhi2lt, he2⟩ := mul_col_add_spec lo1 hi1
    (a.val[1]?.getD 0#u64) (b.val[0]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo2hi, hlo2hi, hlo2hiv⟩ := u128_shr64_spec lo2
  have hlo2hi_lt : lo2hi.val < 3 := by rw [hlo2hiv]; omega
  obtain ⟨c', hc', hc'v⟩ := u128_add_ok hi2 lo2hi (by rw [hmax]; omega)
  refine ⟨UScalar.cast .U64 lo2, c', ?_, by rw [hc'v]; omega, ?_⟩
  · simp only [wide_uint.mul_col1_u384,
      u384_index_ok a 0#usize (by decide), u384_index_ok b 1#usize (by decide),
      u384_index_ok a 1#usize (by decide), u384_index_ok b 0#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, hhi0, bind_tc_ok]
    dsimp only [lo0] at h1
    rw [h1, bind_pair_ok, h2, bind_pair_ok, hlo2hi, bind_tc_ok, hc', bind_tc_ok]
  · rw [u128_cast_u64_val, hc'v, hlo2hiv]
    have hsplit : lo0.val + 2 ^ 64 * hi0.val = carry.val := by rw [hlo0, hhi0v]; omega
    have hdiv : lo2.val % 2 ^ 64 + 2 ^ 64 * (lo2.val / 2 ^ 64) = lo2.val := Nat.mod_add_div _ _
    unfold u384Limb
    linarith [hsplit, hdiv, he1, he2]

private lemma mul_col2_spec (a b : wide_uint.U384) (carry : U128) (hc : carry.val < 2 ^ 70) :
    ∃ (w : U64) (c' : U128), wide_uint.mul_col2_u384 a b carry = ok (w, c') ∧
      c'.val < 2 ^ 70 ∧
      w.val + 2 ^ 64 * c'.val = carry.val +
        u384Limb a 0 * u384Limb b 2 + u384Limb a 1 * u384Limb b 1 + u384Limb a 2 * u384Limb b 0 := by
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  let lo0 := UScalar.cast .U128 (UScalar.cast .U64 carry)
  have hlo0 : lo0.val = carry.val % 2 ^ 64 := by rw [u64_cast_u128_val, u128_cast_u64_val]
  obtain ⟨hi0, hhi0, hhi0v⟩ := u128_shr64_spec carry
  have hlo0_lt : lo0.val < 2 ^ 64 := by rw [hlo0]; exact Nat.mod_lt _ (by decide)
  have hhi0_lt : hi0.val < 2 ^ 6 := by rw [hhi0v]; omega
  obtain ⟨lo1, hi1, h1, hlo1lt, hhi1lt, he1⟩ := mul_col_add_spec lo0 hi0
    (a.val[0]?.getD 0#u64) (b.val[2]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo2, hi2, h2, hlo2lt, hhi2lt, he2⟩ := mul_col_add_spec lo1 hi1
    (a.val[1]?.getD 0#u64) (b.val[1]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo3, hi3, h3, hlo3lt, hhi3lt, he3⟩ := mul_col_add_spec lo2 hi2
    (a.val[2]?.getD 0#u64) (b.val[0]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo3hi, hlo3hi, hlo3hiv⟩ := u128_shr64_spec lo3
  have hlo3hi_lt : lo3hi.val < 4 := by rw [hlo3hiv]; omega
  obtain ⟨c', hc', hc'v⟩ := u128_add_ok hi3 lo3hi (by rw [hmax]; omega)
  refine ⟨UScalar.cast .U64 lo3, c', ?_, by rw [hc'v]; omega, ?_⟩
  · simp only [wide_uint.mul_col2_u384,
      u384_index_ok a 0#usize (by decide), u384_index_ok b 2#usize (by decide),
      u384_index_ok a 1#usize (by decide), u384_index_ok b 1#usize (by decide),
      u384_index_ok a 2#usize (by decide), u384_index_ok b 0#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, hhi0, bind_tc_ok]
    dsimp only [lo0] at h1
    rw [h1, bind_pair_ok, h2, bind_pair_ok, h3, bind_pair_ok, hlo3hi, bind_tc_ok, hc', bind_tc_ok]
  · rw [u128_cast_u64_val, hc'v, hlo3hiv]
    have hsplit : lo0.val + 2 ^ 64 * hi0.val = carry.val := by rw [hlo0, hhi0v]; omega
    have hdiv : lo3.val % 2 ^ 64 + 2 ^ 64 * (lo3.val / 2 ^ 64) = lo3.val := Nat.mod_add_div _ _
    unfold u384Limb
    linarith [hsplit, hdiv, he1, he2, he3]

private lemma mul_col3_spec (a b : wide_uint.U384) (carry : U128) (hc : carry.val < 2 ^ 70) :
    ∃ (w : U64) (c' : U128), wide_uint.mul_col3_u384 a b carry = ok (w, c') ∧
      c'.val < 2 ^ 70 ∧
      w.val + 2 ^ 64 * c'.val = carry.val +
        u384Limb a 0 * u384Limb b 3 + u384Limb a 1 * u384Limb b 2 +
        u384Limb a 2 * u384Limb b 1 + u384Limb a 3 * u384Limb b 0 := by
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  let lo0 := UScalar.cast .U128 (UScalar.cast .U64 carry)
  have hlo0 : lo0.val = carry.val % 2 ^ 64 := by rw [u64_cast_u128_val, u128_cast_u64_val]
  obtain ⟨hi0, hhi0, hhi0v⟩ := u128_shr64_spec carry
  have hlo0_lt : lo0.val < 2 ^ 64 := by rw [hlo0]; exact Nat.mod_lt _ (by decide)
  have hhi0_lt : hi0.val < 2 ^ 6 := by rw [hhi0v]; omega
  obtain ⟨lo1, hi1, h1, hlo1lt, hhi1lt, he1⟩ := mul_col_add_spec lo0 hi0
    (a.val[0]?.getD 0#u64) (b.val[3]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo2, hi2, h2, hlo2lt, hhi2lt, he2⟩ := mul_col_add_spec lo1 hi1
    (a.val[1]?.getD 0#u64) (b.val[2]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo3, hi3, h3, hlo3lt, hhi3lt, he3⟩ := mul_col_add_spec lo2 hi2
    (a.val[2]?.getD 0#u64) (b.val[1]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo4, hi4, h4, hlo4lt, hhi4lt, he4⟩ := mul_col_add_spec lo3 hi3
    (a.val[3]?.getD 0#u64) (b.val[0]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo4hi, hlo4hi, hlo4hiv⟩ := u128_shr64_spec lo4
  have hlo4hi_lt : lo4hi.val < 5 := by rw [hlo4hiv]; omega
  obtain ⟨c', hc', hc'v⟩ := u128_add_ok hi4 lo4hi (by rw [hmax]; omega)
  refine ⟨UScalar.cast .U64 lo4, c', ?_, by rw [hc'v]; omega, ?_⟩
  · simp only [wide_uint.mul_col3_u384,
      u384_index_ok a 0#usize (by decide), u384_index_ok b 3#usize (by decide),
      u384_index_ok a 1#usize (by decide), u384_index_ok b 2#usize (by decide),
      u384_index_ok a 2#usize (by decide), u384_index_ok b 1#usize (by decide),
      u384_index_ok a 3#usize (by decide), u384_index_ok b 0#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, hhi0, bind_tc_ok]
    dsimp only [lo0] at h1
    rw [h1, bind_pair_ok, h2, bind_pair_ok, h3, bind_pair_ok, h4, bind_pair_ok, hlo4hi, bind_tc_ok, hc', bind_tc_ok]
  · rw [u128_cast_u64_val, hc'v, hlo4hiv]
    have hsplit : lo0.val + 2 ^ 64 * hi0.val = carry.val := by rw [hlo0, hhi0v]; omega
    have hdiv : lo4.val % 2 ^ 64 + 2 ^ 64 * (lo4.val / 2 ^ 64) = lo4.val := Nat.mod_add_div _ _
    unfold u384Limb
    linarith [hsplit, hdiv, he1, he2, he3, he4]

private lemma mul_col4_spec (a b : wide_uint.U384) (carry : U128) (hc : carry.val < 2 ^ 70) :
    ∃ (w : U64) (c' : U128), wide_uint.mul_col4_u384 a b carry = ok (w, c') ∧
      c'.val < 2 ^ 70 ∧
      w.val + 2 ^ 64 * c'.val = carry.val +
        u384Limb a 0 * u384Limb b 4 + u384Limb a 1 * u384Limb b 3 +
        u384Limb a 2 * u384Limb b 2 + u384Limb a 3 * u384Limb b 1 +
        u384Limb a 4 * u384Limb b 0 := by
  have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
  let lo0 := UScalar.cast .U128 (UScalar.cast .U64 carry)
  have hlo0 : lo0.val = carry.val % 2 ^ 64 := by rw [u64_cast_u128_val, u128_cast_u64_val]
  obtain ⟨hi0, hhi0, hhi0v⟩ := u128_shr64_spec carry
  have hlo0_lt : lo0.val < 2 ^ 64 := by rw [hlo0]; exact Nat.mod_lt _ (by decide)
  have hhi0_lt : hi0.val < 2 ^ 6 := by rw [hhi0v]; omega
  obtain ⟨lo1, hi1, h1, hlo1lt, hhi1lt, he1⟩ := mul_col_add_spec lo0 hi0
    (a.val[0]?.getD 0#u64) (b.val[4]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo2, hi2, h2, hlo2lt, hhi2lt, he2⟩ := mul_col_add_spec lo1 hi1
    (a.val[1]?.getD 0#u64) (b.val[3]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo3, hi3, h3, hlo3lt, hhi3lt, he3⟩ := mul_col_add_spec lo2 hi2
    (a.val[2]?.getD 0#u64) (b.val[2]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo4, hi4, h4, hlo4lt, hhi4lt, he4⟩ := mul_col_add_spec lo3 hi3
    (a.val[3]?.getD 0#u64) (b.val[1]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo5, hi5, h5, hlo5lt, hhi5lt, he5⟩ := mul_col_add_spec lo4 hi4
    (a.val[4]?.getD 0#u64) (b.val[0]?.getD 0#u64) (by omega) (by omega)
  obtain ⟨lo5hi, hlo5hi, hlo5hiv⟩ := u128_shr64_spec lo5
  have hlo5hi_lt : lo5hi.val < 6 := by rw [hlo5hiv]; omega
  obtain ⟨c', hc', hc'v⟩ := u128_add_ok hi5 lo5hi (by rw [hmax]; omega)
  refine ⟨UScalar.cast .U64 lo5, c', ?_, by rw [hc'v]; omega, ?_⟩
  · simp only [wide_uint.mul_col4_u384,
      u384_index_ok a 0#usize (by decide), u384_index_ok b 4#usize (by decide),
      u384_index_ok a 1#usize (by decide), u384_index_ok b 3#usize (by decide),
      u384_index_ok a 2#usize (by decide), u384_index_ok b 2#usize (by decide),
      u384_index_ok a 3#usize (by decide), u384_index_ok b 1#usize (by decide),
      u384_index_ok a 4#usize (by decide), u384_index_ok b 0#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, hhi0, bind_tc_ok]
    dsimp only [lo0] at h1
    rw [h1, bind_pair_ok, h2, bind_pair_ok, h3, bind_pair_ok, h4, bind_pair_ok, h5, bind_pair_ok,
      hlo5hi, bind_tc_ok, hc', bind_tc_ok]
  · rw [u128_cast_u64_val, hc'v, hlo5hiv]
    have hsplit : lo0.val + 2 ^ 64 * hi0.val = carry.val := by rw [hlo0, hhi0v]; omega
    have hdiv : lo5.val % 2 ^ 64 + 2 ^ 64 * (lo5.val / 2 ^ 64) = lo5.val := Nat.mod_add_div _ _
    unfold u384Limb
    linarith [hsplit, hdiv, he1, he2, he3, he4, he5]

private lemma mul_col5_spec (a b : wide_uint.U384) (carry : U128) (hc : carry.val < 2 ^ 64) :
    ∃ out : Option U64, wide_uint.mul_col5_u384 a b carry = ok out ∧
      (∀ w, out = some w → w.val = carry.val +
        u384Limb a 0 * u384Limb b 5 + u384Limb a 1 * u384Limb b 4 +
        u384Limb a 2 * u384Limb b 3 + u384Limb a 3 * u384Limb b 2 +
        u384Limb a 4 * u384Limb b 1 + u384Limb a 5 * u384Limb b 0) ∧
      (out = none ↔ 2 ^ 64 ≤ carry.val +
        u384Limb a 0 * u384Limb b 5 + u384Limb a 1 * u384Limb b 4 +
        u384Limb a 2 * u384Limb b 3 + u384Limb a 3 * u384Limb b 2 +
        u384Limb a 4 * u384Limb b 1 + u384Limb a 5 * u384Limb b 0) := by
  obtain ⟨lo1, hi1, h1, hlo1lt, hhi1lt, he1⟩ := mul_col_add_spec carry 0#u128
    (a.val[0]?.getD 0#u64) (b.val[5]?.getD 0#u64) (by omega) (by decide)
  have h0 : (0#u128 : U128).val = 0 := rfl
  have hhi1lt' : hi1.val < 2 ^ 64 := by rw [h0, zero_add] at hhi1lt; exact hhi1lt
  obtain ⟨lo2, hi2, h2, hlo2lt, hhi2lt, he2⟩ := mul_col_add_spec lo1 hi1
    (a.val[1]?.getD 0#u64) (b.val[4]?.getD 0#u64) (by linarith) (by linarith)
  obtain ⟨lo3, hi3, h3, hlo3lt, hhi3lt, he3⟩ := mul_col_add_spec lo2 hi2
    (a.val[2]?.getD 0#u64) (b.val[3]?.getD 0#u64) (by linarith) (by linarith)
  obtain ⟨lo4, hi4, h4, hlo4lt, hhi4lt, he4⟩ := mul_col_add_spec lo3 hi3
    (a.val[3]?.getD 0#u64) (b.val[2]?.getD 0#u64) (by linarith) (by linarith)
  obtain ⟨lo5, hi5, h5, hlo5lt, hhi5lt, he5⟩ := mul_col_add_spec lo4 hi4
    (a.val[4]?.getD 0#u64) (b.val[1]?.getD 0#u64) (by linarith) (by linarith)
  obtain ⟨lo6, hi6, h6, _, _, he6⟩ := mul_col_add_spec lo5 hi5
    (a.val[5]?.getD 0#u64) (b.val[0]?.getD 0#u64) (by linarith) (by linarith)
  obtain ⟨lo6hi, hlo6hi, hlo6hiv⟩ := u128_shr64_spec lo6
  have htot : lo6.val + 2 ^ 64 * hi6.val = carry.val +
      u384Limb a 0 * u384Limb b 5 + u384Limb a 1 * u384Limb b 4 +
      u384Limb a 2 * u384Limb b 3 + u384Limb a 3 * u384Limb b 2 +
      u384Limb a 4 * u384Limb b 1 + u384Limb a 5 * u384Limb b 0 := by
    unfold u384Limb; simp only [UScalar.ofNatCore_val_eq, mul_zero, add_zero] at he1
    linarith [he1, he2, he3, he4, he5, he6]
  have hbody : wide_uint.mul_col5_u384 a b carry =
      if hi6 != 0#u128 then ok none
      else if lo6hi != 0#u128 then ok none
      else ok (some (UScalar.cast .U64 lo6)) := by
    simp only [wide_uint.mul_col5_u384,
      u384_index_ok a 0#usize (by decide), u384_index_ok b 5#usize (by decide),
      u384_index_ok a 1#usize (by decide), u384_index_ok b 4#usize (by decide),
      u384_index_ok a 2#usize (by decide), u384_index_ok b 3#usize (by decide),
      u384_index_ok a 3#usize (by decide), u384_index_ok b 2#usize (by decide),
      u384_index_ok a 4#usize (by decide), u384_index_ok b 1#usize (by decide),
      u384_index_ok a 5#usize (by decide), u384_index_ok b 0#usize (by decide),
      UScalar.ofNatCore_val_eq, lift, bind_tc_ok]
    rw [h1, bind_pair_ok, h2, bind_pair_ok, h3, bind_pair_ok,
      h4, bind_pair_ok, h5, bind_pair_ok, h6, bind_pair_ok]
    by_cases hhi6 : (hi6 != 0#u128) = true
    · simp only [hhi6, if_true]
    · simp only [hhi6, hlo6hi, bind_tc_ok]
  by_cases hhi6z : hi6.val = 0
  · have hf1 : (hi6 != 0#u128) = false := by simp [uscalar_eq_iff, hhi6z]
    by_cases hlo6z : lo6hi.val = 0
    · have hf2 : (lo6hi != 0#u128) = false := by simp [uscalar_eq_iff, hlo6z]
      refine ⟨some (UScalar.cast .U64 lo6), by rw [hbody, hf1, hf2]; rfl, ?_, ?_⟩
      · intro w hw; cases hw; rw [u128_cast_u64_val]; omega
      · simp only [reduceCtorEq, false_iff, not_le]; omega
    · have hf2 : (lo6hi != 0#u128) = true := by simp [bne_iff_ne, hlo6z]
      refine ⟨none, by rw [hbody, hf1, hf2]; rfl, (by intro w hw; cases hw), (by simp; omega)⟩
  · have hf1 : (hi6 != 0#u128) = true := by simp [bne_iff_ne, hhi6z]
    refine ⟨none, by rw [hbody, hf1]; rfl, (by intro w hw; cases hw), (by simp; omega)⟩

private lemma nz_u64_spec (x : U64) :
    wide_uint.nz_u64 x = ok (if x.val = 0 then 0#u8 else 1#u8) := by
  unfold wide_uint.nz_u64
  by_cases h : x.val = 0
  · have : (x != 0#u64) = false := by simp [uscalar_eq_iff, h]
    simp [this, h]
  · have : (x != 0#u64) = true := by simp [bne_iff_ne, h]
    simp [this, h]

private lemma u8_ite_and_eq_zero_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 0#u8 else 1#u8) &&& (if Q then 0#u8 else 1#u8)).val = 0 ↔ P ∨ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma has_hi_mul_overflow_spec (a b : wide_uint.U384) :
    ∃ ov : Bool, wide_uint.has_hi_mul_overflow_u384 a b = ok ov ∧
      (ov = false ↔
        (u384Limb a 1 = 0 ∨ u384Limb b 5 = 0) ∧
        (u384Limb a 2 = 0 ∨ (u384Limb b 4 = 0 ∧ u384Limb b 5 = 0)) ∧
        (u384Limb a 3 = 0 ∨ (u384Limb b 3 = 0 ∧ u384Limb b 4 = 0 ∧ u384Limb b 5 = 0)) ∧
        (u384Limb a 4 = 0 ∨ (u384Limb b 2 = 0 ∧ u384Limb b 3 = 0 ∧ u384Limb b 4 = 0 ∧ u384Limb b 5 = 0)) ∧
        (u384Limb a 5 = 0 ∨ (u384Limb b 1 = 0 ∧ u384Limb b 2 = 0 ∧ u384Limb b 3 = 0 ∧ u384Limb b 4 = 0 ∧ u384Limb b 5 = 0))) := by
  simp only [wide_uint.has_hi_mul_overflow_u384,
    u384_index_ok a 1#usize (by decide), u384_index_ok a 2#usize (by decide),
    u384_index_ok a 3#usize (by decide), u384_index_ok a 4#usize (by decide),
    u384_index_ok a 5#usize (by decide),
    u384_index_ok b 1#usize (by decide), u384_index_ok b 2#usize (by decide),
    u384_index_ok b 3#usize (by decide), u384_index_ok b 4#usize (by decide),
    u384_index_ok b 5#usize (by decide),
    nz_u64_spec, lift, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [bne_eq_false_iff_eq, uscalar_eq_iff, UScalar.ofNatCore_val_eq,
    u8_or_val_eq_zero_iff, u8_ite_and_eq_zero_iff, u64_or_val_eq_zero_iff, and_assoc]
  rfl

theorem u384_checked_mul_spec (x y : wide_uint.U384) :
    ∃ out : Option wide_uint.U384, wide_uint.U384.checked_mul x y = ok out ∧
      (∀ p, out = some p → u384Val p = u384Val x * u384Val y) ∧
      (out = none ↔ 2 ^ 384 ≤ u384Val x * u384Val y) := by
  obtain ⟨ov, hov, hov_iff⟩ := has_hi_mul_overflow_spec x y
  by_cases hflag : ov = true
  · subst hflag
    refine ⟨none, by simp [wide_uint.U384.checked_mul, hov, bind_tc_ok],
      (by intro p hp; cases hp), ?_⟩
    simp only [true_iff]
    have hnot : ¬ ((u384Limb x 1 = 0 ∨ u384Limb y 5 = 0) ∧
        (u384Limb x 2 = 0 ∨ (u384Limb y 4 = 0 ∧ u384Limb y 5 = 0)) ∧
        (u384Limb x 3 = 0 ∨ (u384Limb y 3 = 0 ∧ u384Limb y 4 = 0 ∧ u384Limb y 5 = 0)) ∧
        (u384Limb x 4 = 0 ∨ (u384Limb y 2 = 0 ∧ u384Limb y 3 = 0 ∧ u384Limb y 4 = 0 ∧ u384Limb y 5 = 0)) ∧
        (u384Limb x 5 = 0 ∨ (u384Limb y 1 = 0 ∧ u384Limb y 2 = 0 ∧ u384Limb y 3 = 0 ∧ u384Limb y 4 = 0 ∧ u384Limb y 5 = 0))) := by
      intro h; exact Bool.noConfusion (hov_iff.mpr h)
    have hlow : ∀ i j : Nat, 6 ≤ i + j → u384Limb x i ≠ 0 → u384Limb y j ≠ 0 →
        i ≤ 5 → j ≤ 5 → 2 ^ 384 ≤ u384Val x * u384Val y := by
      intro i j hij hxi hyj hi hj
      have hx_ge : 2 ^ (64 * i) ≤ u384Val x := by
        unfold u384Val
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hy_ge : 2 ^ (64 * j) ≤ u384Val y := by
        unfold u384Val
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      calc 2 ^ 384 ≤ 2 ^ (64 * (i + j)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (64 * i) * 2 ^ (64 * j) := by rw [Nat.mul_add, Nat.pow_add]
        _ ≤ u384Val x * u384Val y := Nat.mul_le_mul hx_ge hy_ge
    by_contra hlt
    apply hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; push Not at h; exact hlt (hlow 1 5 (by decide) h.1 h.2 (by decide) (by decide))
    · by_contra h; push Not at h
      by_cases h4 : u384Limb y 4 = 0
      · exact hlt (hlow 2 5 (by decide) h.1 (h.2 h4) (by decide) (by decide))
      · exact hlt (hlow 2 4 (by decide) h.1 h4 (by decide) (by decide))
    · by_contra h; push Not at h
      by_cases h3 : u384Limb y 3 = 0
      · by_cases h4 : u384Limb y 4 = 0
        · exact hlt (hlow 3 5 (by decide) h.1 (h.2 h3 h4) (by decide) (by decide))
        · exact hlt (hlow 3 4 (by decide) h.1 h4 (by decide) (by decide))
      · exact hlt (hlow 3 3 (by decide) h.1 h3 (by decide) (by decide))
    · by_contra h; push Not at h
      by_cases h2 : u384Limb y 2 = 0
      · by_cases h3 : u384Limb y 3 = 0
        · by_cases h4 : u384Limb y 4 = 0
          · exact hlt (hlow 4 5 (by decide) h.1 (h.2 h2 h3 h4) (by decide) (by decide))
          · exact hlt (hlow 4 4 (by decide) h.1 h4 (by decide) (by decide))
        · exact hlt (hlow 4 3 (by decide) h.1 h3 (by decide) (by decide))
      · exact hlt (hlow 4 2 (by decide) h.1 h2 (by decide) (by decide))
    · by_contra h; push Not at h
      by_cases h1 : u384Limb y 1 = 0
      · by_cases h2 : u384Limb y 2 = 0
        · by_cases h3 : u384Limb y 3 = 0
          · by_cases h4 : u384Limb y 4 = 0
            · exact hlt (hlow 5 5 (by decide) h.1 (h.2 h1 h2 h3 h4) (by decide) (by decide))
            · exact hlt (hlow 5 4 (by decide) h.1 h4 (by decide) (by decide))
          · exact hlt (hlow 5 3 (by decide) h.1 h3 (by decide) (by decide))
        · exact hlt (hlow 5 2 (by decide) h.1 h2 (by decide) (by decide))
      · exact hlt (hlow 5 1 (by decide) h.1 h1 (by decide) (by decide))
  · have hfalse : ov = false := by cases ov <;> simp_all
    subst hfalse
    have hhi0 := hov_iff.mp rfl
    have hzero_cross :
        u384Limb x 1 * u384Limb y 5 = 0 ∧
        u384Limb x 2 * u384Limb y 4 = 0 ∧ u384Limb x 2 * u384Limb y 5 = 0 ∧
        u384Limb x 3 * u384Limb y 3 = 0 ∧ u384Limb x 3 * u384Limb y 4 = 0 ∧ u384Limb x 3 * u384Limb y 5 = 0 ∧
        u384Limb x 4 * u384Limb y 2 = 0 ∧ u384Limb x 4 * u384Limb y 3 = 0 ∧ u384Limb x 4 * u384Limb y 4 = 0 ∧ u384Limb x 4 * u384Limb y 5 = 0 ∧
        u384Limb x 5 * u384Limb y 1 = 0 ∧ u384Limb x 5 * u384Limb y 2 = 0 ∧ u384Limb x 5 * u384Limb y 3 = 0 ∧ u384Limb x 5 * u384Limb y 4 = 0 ∧ u384Limb x 5 * u384Limb y 5 = 0 := by
      rcases hhi0 with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases h1 with h | h <;> simp [h]
      · rcases h2 with h | ⟨h, _⟩ <;> simp [h]
      · rcases h2 with h | ⟨_, h⟩ <;> simp [h]
      · rcases h3 with h | ⟨h, _, _⟩ <;> simp [h]
      · rcases h3 with h | ⟨_, h, _⟩ <;> simp [h]
      · rcases h3 with h | ⟨_, _, h⟩ <;> simp [h]
      · rcases h4 with h | ⟨h, _, _, _⟩ <;> simp [h]
      · rcases h4 with h | ⟨_, h, _, _⟩ <;> simp [h]
      · rcases h4 with h | ⟨_, _, h, _⟩ <;> simp [h]
      · rcases h4 with h | ⟨_, _, _, h⟩ <;> simp [h]
      · rcases h5 with h | ⟨h, _, _, _, _⟩ <;> simp [h]
      · rcases h5 with h | ⟨_, h, _, _, _⟩ <;> simp [h]
      · rcases h5 with h | ⟨_, _, h, _, _⟩ <;> simp [h]
      · rcases h5 with h | ⟨_, _, _, h, _⟩ <;> simp [h]
      · rcases h5 with h | ⟨_, _, _, _, h⟩ <;> simp [h]
    have hmax : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
    let x0 := UScalar.cast .U128 (x.val[0]?.getD 0#u64)
    let y0 := UScalar.cast .U128 (y.val[0]?.getD 0#u64)
    have hx0v : x0.val = u384Limb x 0 := u64_cast_u128_val _
    have hy0v : y0.val = u384Limb y 0 := u64_cast_u128_val _
    have hp00 : u384Limb x 0 * u384Limb y 0 < 2 ^ 128 :=
      u64_mul_lt (x.val[0]?.getD 0#u64) (y.val[0]?.getD 0#u64)
    obtain ⟨c0, hc0, hc0v⟩ := u128_mul_ok x0 y0 (by rw [hx0v, hy0v, hmax]; omega)
    let w0 := UScalar.cast .U64 c0
    obtain ⟨carry0, hcarry0, hcarry0v⟩ := u128_shr64_spec c0
    have hw0_eq : w0.val + 2 ^ 64 * carry0.val = u384Limb x 0 * u384Limb y 0 := by
      rw [u128_cast_u64_val, hcarry0v, hc0v, hx0v, hy0v]; omega
    have hcarry0_lt : carry0.val < 2 ^ 70 := by rw [hcarry0v, hc0v, hx0v, hy0v]; omega
    obtain ⟨w1, carry1, hm1, hc1lt, hw1_eq⟩ := mul_col1_spec x y carry0 hcarry0_lt
    obtain ⟨w2, carry2, hm2, hc2lt, hw2_eq⟩ := mul_col2_spec x y carry1 hc1lt
    obtain ⟨w3, carry3, hm3, hc3lt, hw3_eq⟩ := mul_col3_spec x y carry2 hc2lt
    obtain ⟨w4, carry4, hm4, hc4lt, hw4_eq⟩ := mul_col4_spec x y carry3 hc3lt
    obtain ⟨c4hi, hc4hi, hc4hiv⟩ := u128_shr64_spec carry4
    have hpoly :
        u384Val x * u384Val y =
          w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val + 2 ^ 256 * w4.val +
          2 ^ 320 * (carry4.val +
            u384Limb x 0 * u384Limb y 5 + u384Limb x 1 * u384Limb y 4 +
            u384Limb x 2 * u384Limb y 3 + u384Limb x 3 * u384Limb y 2 +
            u384Limb x 4 * u384Limb y 1 + u384Limb x 5 * u384Limb y 0) := by
      rcases hzero_cross with ⟨z15, z24, z25, z33, z34, z35, z42, z43, z44, z45, z51, z52, z53, z54, z55⟩
      unfold u384Val
      have hexp :
          (u384Limb x 0 + 2 ^ 64 * u384Limb x 1 + 2 ^ 128 * u384Limb x 2 + 2 ^ 192 * u384Limb x 3 +
            2 ^ 256 * u384Limb x 4 + 2 ^ 320 * u384Limb x 5) *
          (u384Limb y 0 + 2 ^ 64 * u384Limb y 1 + 2 ^ 128 * u384Limb y 2 + 2 ^ 192 * u384Limb y 3 +
            2 ^ 256 * u384Limb y 4 + 2 ^ 320 * u384Limb y 5) =
          (u384Limb x 0 * u384Limb y 0) +
          2 ^ 64 * (u384Limb x 0 * u384Limb y 1 + u384Limb x 1 * u384Limb y 0) +
          2 ^ 128 * (u384Limb x 0 * u384Limb y 2 + u384Limb x 1 * u384Limb y 1 + u384Limb x 2 * u384Limb y 0) +
          2 ^ 192 * (u384Limb x 0 * u384Limb y 3 + u384Limb x 1 * u384Limb y 2 + u384Limb x 2 * u384Limb y 1 + u384Limb x 3 * u384Limb y 0) +
          2 ^ 256 * (u384Limb x 0 * u384Limb y 4 + u384Limb x 1 * u384Limb y 3 + u384Limb x 2 * u384Limb y 2 + u384Limb x 3 * u384Limb y 1 + u384Limb x 4 * u384Limb y 0) +
          2 ^ 320 * (u384Limb x 0 * u384Limb y 5 + u384Limb x 1 * u384Limb y 4 + u384Limb x 2 * u384Limb y 3 + u384Limb x 3 * u384Limb y 2 + u384Limb x 4 * u384Limb y 1 + u384Limb x 5 * u384Limb y 0) +
          2 ^ 384 * (u384Limb x 1 * u384Limb y 5 + u384Limb x 2 * u384Limb y 4 + u384Limb x 3 * u384Limb y 3 + u384Limb x 4 * u384Limb y 2 + u384Limb x 5 * u384Limb y 1) +
          2 ^ 448 * (u384Limb x 2 * u384Limb y 5 + u384Limb x 3 * u384Limb y 4 + u384Limb x 4 * u384Limb y 3 + u384Limb x 5 * u384Limb y 2) +
          2 ^ 512 * (u384Limb x 3 * u384Limb y 5 + u384Limb x 4 * u384Limb y 4 + u384Limb x 5 * u384Limb y 3) +
          2 ^ 576 * (u384Limb x 4 * u384Limb y 5 + u384Limb x 5 * u384Limb y 4) +
          2 ^ 640 * (u384Limb x 5 * u384Limb y 5) := by ring
      rw [hexp, z15, z24, z25, z33, z34, z35, z42, z43, z44, z45, z51, z52, z53, z54, z55]
      linarith [hw0_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq]
    have hbody : wide_uint.U384.checked_mul x y =
        (if c4hi != 0#u128 then ok none
        else do
          let o ← wide_uint.mul_col5_u384 x y carry4
          match o with
          | none => ok none
          | some w5 => ok (some (Array.make 6#usize [w0, w1, w2, w3, w4, w5]))) := by
      simp only [wide_uint.U384.checked_mul, hov, Bool.false_eq_true, if_false,
        u384_index_ok x 0#usize (by decide), u384_index_ok y 0#usize (by decide),
        UScalar.ofNatCore_val_eq, lift, bind_tc_ok]
      dsimp only [x0, y0] at hc0
      rw [hc0, bind_tc_ok, hcarry0, bind_tc_ok, hm1, bind_pair_ok,
        hm2, bind_pair_ok, hm3, bind_pair_ok, hm4, bind_pair_ok, hc4hi, bind_tc_ok]
      rfl
    by_cases hc4z : c4hi.val = 0
    · have hf4 : (c4hi != 0#u128) = false := by simp [uscalar_eq_iff, hc4z]
      have hcarry4_lt64 : carry4.val < 2 ^ 64 := by rw [hc4hiv] at hc4z; omega
      obtain ⟨o5, hm5, hm5some, hm5none⟩ := mul_col5_spec x y carry4 hcarry4_lt64
      cases o5 with
      | none =>
          have hge : 2 ^ 64 ≤ carry4.val +
              u384Limb x 0 * u384Limb y 5 + u384Limb x 1 * u384Limb y 4 +
              u384Limb x 2 * u384Limb y 3 + u384Limb x 3 * u384Limb y 2 +
              u384Limb x 4 * u384Limb y 1 + u384Limb x 5 * u384Limb y 0 := hm5none.mp rfl
          refine ⟨none, by rw [hbody, hf4]; simp [hm5], (by intro p hp; cases hp), (by simp; omega)⟩
      | some w5 =>
          have hw5v := hm5some w5 rfl
          have hw5_lt := u64_val_lt w5
          have hw0_lt := u64_val_lt w0
          have hw1_lt := u64_val_lt w1
          have hw2_lt := u64_val_lt w2
          have hw3_lt := u64_val_lt w3
          have hw4_lt := u64_val_lt w4
          refine ⟨some (Array.make 6#usize [w0, w1, w2, w3, w4, w5]),
            by rw [hbody, hf4]; simp [hm5], ?_, ?_⟩
          · intro p hp; cases hp; rw [u384Val_make]; omega
          · simp only [reduceCtorEq, false_iff, not_le]; omega
    · have hf4 : (c4hi != 0#u128) = true := by simp [bne_iff_ne, hc4z]
      have hge64 : 2 ^ 64 ≤ carry4.val := by rw [hc4hiv] at hc4z; omega
      refine ⟨none, by rw [hbody, hf4]; rfl, (by intro p hp; cases hp), (by simp; omega)⟩

/-! ### Bit Length of Extracted Rust `U384` -/

private lemma u64_shr_u32_and_one (w : U64) (s : U32) (hs : s.val < 64) :
    ∃ (q : U64), (w >>> s) = ok q ∧
      ((q &&& 1#u64) != 0#u64) = (w.val / 2 ^ s.val % 2 == 1) := by
  have hspec := U64.ShiftRight_spec w s (by simpa using hs)
  obtain ⟨q, hq, hqval, _⟩ := spec_imp_exists hspec
  refine ⟨q, hq, ?_⟩
  have hqdiv : q.val = w.val / 2 ^ s.val := by
    rw [hqval, Nat.shiftRight_eq_div_pow]
  have hand : (q &&& 1#u64).val = q.val % 2 := by
    change (q.bv &&& 1#64).toNat = q.bv.toNat % 2
    rw [BitVec.toNat_and]
    simp
  have hmod : q.val % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← hqdiv]
  by_cases h0 : q.val % 2 = 0
  · have h1 : (q &&& 1#u64).val = 0 := by rw [hand, h0]
    have hf : ((q &&& 1#u64) != 0#u64) = false := by simp [uscalar_eq_iff, h1]
    simp [hf, h0]
  · have h1 : q.val % 2 = 1 := by omega
    have hnz : (q &&& 1#u64).val ≠ 0 := by rw [hand, h1]; decide
    have ht : ((q &&& 1#u64) != 0#u64) = true := by
      rw [bne_iff_ne]
      intro heq
      exact hnz (by rw [heq]; rfl)
    simp [ht, h1]

private lemma u384Val_div_pow2_mod2 (x : wide_uint.U384) (k : Nat) (hk : k < 384) :
    u384Val x / 2 ^ k % 2 = u384Limb x (k / 64) / 2 ^ (k % 64) % 2 := by
  have h0 := u384Limb_lt x 0; have h1 := u384Limb_lt x 1
  have h2 := u384Limb_lt x 2; have h3 := u384Limb_lt x 3
  have h4 := u384Limb_lt x 4; have h5 := u384Limb_lt x 5
  have hq : k / 64 < 6 := by omega
  have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
  have hk_eq : k = 64 * (k / 64) + k % 64 := by omega
  have hpow : 2 ^ k = 2 ^ (64 * (k / 64)) * 2 ^ (k % 64) := by
    conv_lhs => rw [hk_eq, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hlimb_div : u384Val x / 2 ^ (64 * (k / 64)) % 2 ^ 64 = u384Limb x (k / 64) := by
    unfold u384Val
    have hq_cases : k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 ∨ k / 64 = 3 ∨ k / 64 = 4 ∨ k / 64 = 5 := by omega
    rcases hq_cases with h | h | h | h | h | h <;> rw [h] <;> omega
  have hshift_mod : ∀ N : Nat, (N / 2 ^ (k % 64)) % 2 = ((N % 2 ^ 64) / 2 ^ (k % 64)) % 2 := by
    intro N
    have h64 : 2 ^ 64 = 2 ^ (k % 64) * 2 ^ (64 - k % 64) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hr)]
    have hdiv_ge1 : 1 ≤ 64 - k % 64 := by omega
    have h2dvd : 2 ∣ 2 ^ (64 - k % 64) := by
      obtain ⟨m, hm⟩ : ∃ m, 64 - k % 64 = m + 1 := ⟨64 - k % 64 - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      exact ⟨2 ^ m, by ring⟩
    have hsplit : N = N % 2 ^ 64 + 2 ^ (k % 64) * (2 ^ (64 - k % 64) * (N / 2 ^ 64)) := by
      have hmd := Nat.mod_add_div N (2 ^ 64)
      rw [← mul_assoc, ← h64]
      exact hmd.symm
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
    rcases h2dvd with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  rw [hshift_mod, hlimb_div]

theorem u384_bit_spec (x : wide_uint.U384) (b : U32) (hb : b.val < 384) :
    wide_uint.U384.bit x b = ok (u384Val x / 2 ^ b.val % 2 == 1) := by
  have hge : ¬ (b ≥ 384#u32) := by
    simpa [ge_iff_le, UScalar.le_equiv] using (Nat.not_le.mpr hb)
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists (U32.div_spec b (y := 64#u32) (by decide))
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (U32.rem_spec b (y := 64#u32) (by decide))
  have hqlt : q.val < 6 := by rw [hqv]; change b.val / 64 < 6; omega
  have hrlt : r.val < 64 := by rw [hrv]; change b.val % 64 < 64; exact Nat.mod_lt _ (by decide)
  have hcast : (UScalar.cast .Usize q).val = q.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have hbits : 32 ≤ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    calc q.val < 6 := hqlt
      _ < 2 ^ 32 := by decide
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hidx := u384_index_ok x (UScalar.cast .Usize q) (by omega)
  rw [hcast] at hidx
  obtain ⟨sh, hsh, hsh_eq⟩ := u64_shr_u32_and_one (x.val[q.val]?.getD 0#u64) r hrlt
  simp only [wide_uint.U384.bit, hge, if_false, hq, hr, hidx, hsh, lift, bind_tc_ok]
  rw [hsh_eq, u384Val_div_pow2_mod2 x b.val hb]
  congr 1
  rw [hqv, hrv]
  rfl

private lemma lt_pow2_of_top_bit_zero {n k : Nat} (hlt : n < 2 ^ (k + 1)) (hbit : n / 2 ^ k % 2 = 0) :
    n < 2 ^ k := by
  have hdiv : n / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
    rw [mul_comm, ← Nat.pow_succ]
    exact hlt
  cases hq : n / 2 ^ k with
  | zero => exact (Nat.div_eq_zero_iff.mp hq).resolve_left (by positivity)
  | succ m =>
      rw [hq] at hdiv hbit
      have hm : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hdiv)
      subst hm
      exact absurd hbit (by decide)

private theorem bit_len_u384_loop_spec (x : wide_uint.U384) (bit : U32) (found : Bool)
    (hbit : bit.val ≤ 384) (hlt : u384Val x < 2 ^ bit.val) :
    ∃ out : U32, diophantine_reduce.bit_len_u384_loop x bit found = ok out ∧
      out.val ≤ 384 ∧ u384Val x < 2 ^ out.val := by
  by_cases hpos : 0 < bit.val
  · by_cases hfound : found = true
    · subst hfound
      refine ⟨bit, ?_, hbit, hlt⟩
      change loop _ (bit, true) = _
      rw [loop.eq_1]
      have hgt : bit > 0#u32 := by simpa [gt_iff_lt, UScalar.lt_equiv] using hpos
      simp [diophantine_reduce.bit_len_u384_loop.body, hgt]
    · have hfn : found = false := by cases found <;> simp_all
      subst hfn
      obtain ⟨prev, hprev, hprevv, _⟩ := spec_imp_exists
        (U32.sub_spec (x := bit) (y := 1#u32) (by change 1 ≤ bit.val; omega))
      have hprev_eq : prev.val = bit.val - 1 := by simpa using hprevv
      have hprev_lt : prev.val < 384 := by omega
      have hstep_bit := u384_bit_spec x prev hprev_lt
      have hgt : bit > 0#u32 := by simpa [gt_iff_lt, UScalar.lt_equiv] using hpos
      by_cases htop : (u384Val x / 2 ^ prev.val % 2 == 1) = true
      · obtain ⟨out, hout, hout_le, hout_lt⟩ :=
          bit_len_u384_loop_spec x bit true hbit hlt
        refine ⟨out, ?_, hout_le, hout_lt⟩
        change loop _ (bit, false) = _
        rw [loop.eq_1]
        simp only [diophantine_reduce.bit_len_u384_loop.body, hgt, if_true, Bool.false_eq_true,
          if_false, hprev, hstep_bit, htop, bind_tc_ok]
        exact hout
      · have htop0 : u384Val x / 2 ^ prev.val % 2 = 0 := by
          have hmod : u384Val x / 2 ^ prev.val % 2 < 2 := Nat.mod_lt _ (by decide)
          simp only [beq_iff_eq] at htop
          omega
        have hlt' : u384Val x < 2 ^ prev.val := by
          apply lt_pow2_of_top_bit_zero _ htop0
          have : prev.val + 1 = bit.val := by omega
          rwa [this]
        have htopf : (u384Val x / 2 ^ prev.val % 2 == 1) = false := by simp [htop0]
        obtain ⟨out, hout, hout_le, hout_lt⟩ :=
          bit_len_u384_loop_spec x prev false (by omega) hlt'
        refine ⟨out, ?_, hout_le, hout_lt⟩
        change loop _ (bit, false) = _
        rw [loop.eq_1]
        simp only [diophantine_reduce.bit_len_u384_loop.body, hgt, if_true, Bool.false_eq_true,
          if_false, hprev, hstep_bit, htopf, bind_tc_ok]
        exact hout
  · refine ⟨bit, ?_, hbit, hlt⟩
    change loop _ (bit, found) = _
    rw [loop.eq_1]
    have hgt : ¬ (bit > 0#u32) := by simpa [gt_iff_lt, UScalar.lt_equiv] using hpos
    simp [diophantine_reduce.bit_len_u384_loop.body, hgt]
termination_by bit.val * 2 + (if found then 0 else 1)
decreasing_by
  · simp [hfn]
  · simp [hfn]; omega

theorem bit_len_u384_spec (x : wide_uint.U384) :
    ∃ bits : U32, diophantine_reduce.bit_len_u384 x = ok bits ∧
      bits.val ≤ 384 ∧ u384Val x < 2 ^ bits.val :=
  bit_len_u384_loop_spec x 384#u32 false (by decide) (u384Val_lt x)

/-! ## Section 2: Exact `Int` Semantics of Extracted Rust `S384`, `dot3_eq_zero_s384`, and `gcd_u128` -/

/-- Exact signed integer value of an extracted `S384`. -/
def s384Val (s : wide_uint.S384) : Int :=
  if s.neg then -(u384Val s.mag : Int) else (u384Val s.mag : Int)

theorem s384_ZERO_val : s384Val wide_uint.S384.ZERO = 0 := by
  simp [s384Val, wide_uint.S384.ZERO, u384_ZERO_val]

theorem s384_new_spec (mag : wide_uint.U384) (neg : Bool) :
    ∃ s : wide_uint.S384, wide_uint.S384.new mag neg = ok s ∧
      s384Val s = (if neg then -(u384Val mag : Int) else (u384Val mag : Int)) ∧
      u384Val s.mag = u384Val mag := by
  unfold wide_uint.S384.new
  by_cases hn : neg = true
  · subst hn
    rw [if_pos rfl, u384_is_zero_spec, bind_tc_ok]
    refine ⟨_, rfl, ?_, rfl⟩
    unfold s384Val
    by_cases hz : u384Val mag = 0 <;> simp [hz]
  · have hnf : neg = false := by cases neg <;> simp_all
    subst hnf
    exact ⟨{ mag := mag, neg := false }, rfl, by simp [s384Val], rfl⟩

private lemma i128_hcast_nonneg_val (v : I128) (hv : 0 ≤ v.val) :
    ((IScalar.hcast .U128 v).val : Int) = v.val := by
  have hle : v.val ≤ (UScalar.max UScalarTy.U128 : Int) := by
    have h1 := v.hBounds.2
    simp only [UScalar.max, UScalarTy.numBits, IScalarTy.numBits] at h1 ⊢
    norm_num at h1 ⊢
    omega
  have hspec := IScalar.hcast_inBounds_spec .U128 v ⟨hv, hle⟩
  simpa [lift] using hspec

private lemma i128_min_val_eq : core.num.I128.MIN.val = -(2 ^ 127 : Int) := by
  decide

private lemma iscalar_i128_min_eq_rmin : IScalar.min IScalarTy.I128 = core.num.I128.MIN.val := by
  rw [i128_min_val_eq]
  simp only [IScalar.min, IScalarTy.numBits]

theorem abs_i128_to_u128_spec (v : I128) :
    ∃ u : U128, wide_uint.abs_i128_to_u128 v = ok u ∧ (u.val : Int) = |v.val| := by
  unfold wide_uint.abs_i128_to_u128
  by_cases hmin : v = core.num.I128.MIN
  · subst hmin
    obtain ⟨u, hu, huv, _⟩ := spec_imp_exists
      (U128.ShiftLeft_IScalar_spec 1#u128 127#i32 (by decide) (by decide))
    refine ⟨u, by simp [hu], ?_⟩
    have hu127 : u.val = 2 ^ 127 := by rw [huv]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
    rw [hu127, i128_min_val_eq]
    norm_num
  · rw [if_neg hmin]
    by_cases hneg : v < 0#i128
    · rw [if_pos hneg]
      have hvneg : v.val < 0 := by simpa [IScalar.lt_equiv] using hneg
      have hne : v.val ≠ IScalar.min IScalarTy.I128 := by
        intro heq
        apply hmin
        apply IScalar.eq_of_val_eq
        exact heq.trans iscalar_i128_min_eq_rmin
      obtain ⟨nv, hnv, hnvv⟩ := spec_imp_exists (HNeg.hNeg.step v hne)
      refine ⟨IScalar.hcast .U128 nv, by simp [hnv, bind_tc_ok], ?_⟩
      rw [i128_hcast_nonneg_val nv (by omega), hnvv, abs_of_neg hvneg]
    · rw [if_neg hneg]
      have hvnn : 0 ≤ v.val := by
        have : ¬ (v.val < 0) := by simpa [IScalar.lt_equiv] using hneg
        omega
      refine ⟨IScalar.hcast .U128 v, rfl, ?_⟩
      rw [i128_hcast_nonneg_val v hvnn, abs_of_nonneg hvnn]

theorem diophantine_abs_i128_u128_spec (v : I128) :
    ∃ u : U128, diophantine_reduce.abs_i128_u128 v = ok u ∧ (u.val : Int) = |v.val| := by
  unfold diophantine_reduce.abs_i128_u128
  by_cases hmin : v = core.num.I128.MIN
  · subst hmin
    obtain ⟨u, hu, huv, _⟩ := spec_imp_exists
      (U128.ShiftLeft_IScalar_spec 1#u128 127#i32 (by decide) (by decide))
    refine ⟨u, by simp [hu], ?_⟩
    have hu127 : u.val = 2 ^ 127 := by rw [huv]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
    rw [hu127, i128_min_val_eq]
    norm_num
  · rw [if_neg hmin]
    by_cases hneg : v < 0#i128
    · rw [if_pos hneg]
      have hvneg : v.val < 0 := by simpa [IScalar.lt_equiv] using hneg
      have hvgt : -(2 ^ 127 : Int) < v.val := by
        have h1 := v.hBounds.1
        simp only [IScalarTy.numBits] at h1
        norm_num at h1
        have hne : v.val ≠ -(2 ^ 127 : Int) := by
          intro heq
          apply hmin
          apply IScalar.eq_of_val_eq
          exact heq.trans i128_min_val_eq.symm
        omega
      let w := core.num.I128.wrapping_sub 0#i128 v
      have hwval : w.val = -v.val := by
        change ((0#128 - v.bv : BitVec 128).toInt) = -v.bv.toInt
        rw [BitVec.toInt_sub]
        have h0 : (0#128 : BitVec 128).toInt = 0 := by decide
        rw [h0, zero_sub]
        change (-v.val).bmod (2 ^ 128) = -v.val
        rw [Int.bmod_eq_of_le_mul_two]
        · norm_num; omega
        · norm_num; omega
      refine ⟨IScalar.hcast .U128 w, by simp [lift, bind_tc_ok, w], ?_⟩
      rw [i128_hcast_nonneg_val w (by omega), hwval, abs_of_neg hvneg]
    · rw [if_neg hneg]
      have hvnn : 0 ≤ v.val := by
        have : ¬ (v.val < 0) := by simpa [IScalar.lt_equiv] using hneg
        omega
      refine ⟨IScalar.hcast .U128 v, rfl, ?_⟩
      rw [i128_hcast_nonneg_val v hvnn, abs_of_nonneg hvnn]

theorem s384_from_i128_spec (v : I128) :
    ∃ s : wide_uint.S384, wide_uint.S384.from_i128 v = ok s ∧ s384Val s = v.val := by
  obtain ⟨uabs, habs, habsv⟩ := abs_i128_to_u128_spec v
  obtain ⟨umag, hmag, hmagv⟩ := u384_from_u128_spec uabs
  obtain ⟨s, hs, hsv, _⟩ := s384_new_spec umag (decide (v < 0#i128))
  refine ⟨s, ?_, ?_⟩
  · simp only [wide_uint.S384.from_i128, habs, hmag, bind_tc_ok]
    exact hs
  · rw [hsv, hmagv, habsv]
    by_cases h : v < 0#i128
    · have hvneg : v.val < 0 := by simpa [IScalar.lt_equiv] using h
      simp [h, abs_of_neg hvneg]
    · have hvnn : 0 ≤ v.val := by
        have : ¬ (v.val < 0) := by simpa [IScalar.lt_equiv] using h
        omega
      simp [h, abs_of_nonneg hvnn]

theorem s384_checked_mul_spec (x y : wide_uint.S384) :
    ∃ out : Option wide_uint.S384, wide_uint.S384.checked_mul x y = ok out ∧
      (∀ p, out = some p → s384Val p = s384Val x * s384Val y) := by
  obtain ⟨om, hm, hmsome, _⟩ := u384_checked_mul_spec x.mag y.mag
  cases om with
  | none =>
      exact ⟨none, by simp [wide_uint.S384.checked_mul, hm, bind_tc_ok], by intro p hp; cases hp⟩
  | some mag =>
      obtain ⟨s, hs, hsv, _⟩ := s384_new_spec mag (x.neg != y.neg)
      refine ⟨some s, by simp [wide_uint.S384.checked_mul, hm, hs, bind_tc_ok], ?_⟩
      intro p hp; cases hp
      rw [hsv, hmsome mag rfl]
      unfold s384Val
      cases x.neg <;> cases y.neg <;> simp

theorem s384_checked_add_spec (x y : wide_uint.S384) :
    ∃ out : Option wide_uint.S384, wide_uint.S384.checked_add x y = ok out ∧
      (∀ s, out = some s → s384Val s = s384Val x + s384Val y) := by
  obtain ⟨a, ha, hav, _⟩ := s384_new_spec x.mag x.neg
  obtain ⟨b, hb, hbv, _⟩ := s384_new_spec y.mag y.neg
  have hax : s384Val a = s384Val x := by rw [hav]; rfl
  have hby : s384Val b = s384Val y := by rw [hbv]; rfl
  by_cases hsame : a.neg = b.neg
  · obtain ⟨os, hs, hssome, _⟩ := u384_checked_add_spec a.mag b.mag
    cases os with
    | none =>
        refine ⟨none, ?_, by intro s h; cases h⟩
        rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_pos hsame, hs, bind_tc_ok]
    | some sum =>
        obtain ⟨res, hres, hresv, _⟩ := s384_new_spec sum a.neg
        refine ⟨some res, ?_, ?_⟩
        · rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_pos hsame, hs, bind_tc_ok]
          dsimp only
          rw [hres, bind_tc_ok]
        · intro s h; cases h
          rw [hresv, hssome sum rfl, ← hax, ← hby]
          unfold s384Val
          rw [← hsame]
          cases a.neg
          · simp
          · simp; ring
  · obtain ⟨ord, hord, _, hord0, _, _, hordgt, _⟩ := u384_cmp_spec a.mag b.mag
    by_cases hz : ord = 0#i8
    · have heq : u384Val a.mag = u384Val b.mag := hord0.mp hz
      refine ⟨some wide_uint.S384.ZERO, ?_, ?_⟩
      · rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_neg hsame, hord, bind_tc_ok, if_pos hz]
      · intro s h; cases h
        rw [s384_ZERO_val, ← hax, ← hby]
        unfold s384Val
        cases ha' : a.neg <;> cases hb' : b.neg <;> simp_all
    · by_cases hgt : ord > 0#i8
      · obtain ⟨od, hd, hdsome, _⟩ := u384_checked_sub_spec a.mag b.mag
        cases od with
        | none =>
            refine ⟨none, ?_, by intro s h; cases h⟩
            rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_neg hsame,
              hord, bind_tc_ok, if_neg hz, if_pos hgt, hd, bind_tc_ok]
        | some diff =>
            obtain ⟨res, hres, hresv, _⟩ := s384_new_spec diff a.neg
            refine ⟨some res, ?_, ?_⟩
            · rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_neg hsame,
                hord, bind_tc_ok, if_neg hz, if_pos hgt, hd, bind_tc_ok]
              dsimp only
              rw [hres, bind_tc_ok]
            · intro s h; cases h
              have hdiff := (hdsome diff rfl).2
              rw [hresv, ← hax, ← hby]
              unfold s384Val
              cases ha' : a.neg <;> cases hb' : b.neg <;> simp_all <;> omega
      · obtain ⟨od, hd, hdsome, _⟩ := u384_checked_sub_spec b.mag a.mag
        cases od with
        | none =>
            refine ⟨none, ?_, by intro s h; cases h⟩
            rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_neg hsame,
              hord, bind_tc_ok, if_neg hz, if_neg hgt, hd, bind_tc_ok]
        | some diff =>
            obtain ⟨res, hres, hresv, _⟩ := s384_new_spec diff b.neg
            refine ⟨some res, ?_, ?_⟩
            · rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok, if_neg hsame,
                hord, bind_tc_ok, if_neg hz, if_neg hgt, hd, bind_tc_ok]
              dsimp only
              rw [hres, bind_tc_ok]
            · intro s h; cases h
              have hdiff := (hdsome diff rfl).2
              rw [hresv, ← hax, ← hby]
              unfold s384Val
              cases ha' : a.neg <;> cases hb' : b.neg <;> simp_all <;> omega

private lemma arr3_i128_index_ok (x : Array I128 3#usize) (i : Usize) (hi : i.val < 3) :
    Array.index_usize x i = ok (x.val[i.val]?.getD 0#i128) := by
  have hlen : i.val < x.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private lemma arr3_u128_index_ok (x : Array U128 3#usize) (i : Usize) (hi : i.val < 3) :
    Array.index_usize x i = ok (x.val[i.val]?.getD 0#u128) := by
  have hlen : i.val < x.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

/-- Helper extracting the `i`-th entry of an `Array I128 3#usize` as a mathematical `ℤ`. -/
def i128Arr3 (x : Array I128 3#usize) (i : Fin 3) : Int :=
  (x.val[i.val]?.getD 0#i128).val

/-- Helper extracting the `i`-th entry of an `Array U128 3#usize` as a mathematical `ℕ`. -/
def u128Arr3 (x : Array U128 3#usize) (i : Fin 3) : Nat :=
  (x.val[i.val]?.getD 0#u128).val

theorem dot3_eq_zero_s384_sound (a c : Array I128 3#usize) (b : Bool)
    (h : diophantine_reduce.dot3_eq_zero_s384 a c = ok (CertVerdict.Accept b)) :
    b = decide (i128Arr3 a 0 * i128Arr3 c 0 + i128Arr3 a 1 * i128Arr3 c 1 + i128Arr3 a 2 * i128Arr3 c 2 = 0) := by
  obtain ⟨sa0, hsa0, hsa0v⟩ := s384_from_i128_spec (a.val[0]?.getD 0#i128)
  obtain ⟨sc0, hsc0, hsc0v⟩ := s384_from_i128_spec (c.val[0]?.getD 0#i128)
  obtain ⟨op0, hop0, hop0v⟩ := s384_checked_mul_spec sa0 sc0
  simp only [diophantine_reduce.dot3_eq_zero_s384,
    arr3_i128_index_ok a 0#usize (by decide), arr3_i128_index_ok c 0#usize (by decide),
    UScalar.ofNatCore_val_eq, hsa0, hsc0, hop0, bind_tc_ok] at h
  cases op0 with
  | none => cases h
  | some p0 =>
      obtain ⟨sa1, hsa1, hsa1v⟩ := s384_from_i128_spec (a.val[1]?.getD 0#i128)
      obtain ⟨sc1, hsc1, hsc1v⟩ := s384_from_i128_spec (c.val[1]?.getD 0#i128)
      obtain ⟨op1, hop1, hop1v⟩ := s384_checked_mul_spec sa1 sc1
      simp only [arr3_i128_index_ok a 1#usize (by decide), arr3_i128_index_ok c 1#usize (by decide),
        UScalar.ofNatCore_val_eq, hsa1, hsc1, hop1, bind_tc_ok] at h
      cases op1 with
      | none => cases h
      | some p1 =>
          obtain ⟨sa2, hsa2, hsa2v⟩ := s384_from_i128_spec (a.val[2]?.getD 0#i128)
          obtain ⟨sc2, hsc2, hsc2v⟩ := s384_from_i128_spec (c.val[2]?.getD 0#i128)
          obtain ⟨op2, hop2, hop2v⟩ := s384_checked_mul_spec sa2 sc2
          simp only [arr3_i128_index_ok a 2#usize (by decide), arr3_i128_index_ok c 2#usize (by decide),
            UScalar.ofNatCore_val_eq, hsa2, hsc2, hop2, bind_tc_ok] at h
          cases op2 with
          | none => cases h
          | some p2 =>
              obtain ⟨os01, hos01, hos01v⟩ := s384_checked_add_spec p0 p1
              simp only [hos01, bind_tc_ok] at h
              cases os01 with
              | none => cases h
              | some s01 =>
                  obtain ⟨odot, hodot, hodotv⟩ := s384_checked_add_spec s01 p2
                  simp only [hodot, bind_tc_ok] at h
                  cases odot with
                  | none => cases h
                  | some dot =>
                      simp only [wide_uint.S384.impl.mag, u384_is_zero_spec, bind_tc_ok] at h
                      have hb : b = decide (u384Val dot.mag = 0) := by
                        injection h with h1
                        injection h1 with h2
                        exact h2.symm
                      rw [hb]
                      have hdot_val : s384Val dot =
                          i128Arr3 a 0 * i128Arr3 c 0 + i128Arr3 a 1 * i128Arr3 c 1 + i128Arr3 a 2 * i128Arr3 c 2 := by
                        rw [hodotv dot rfl, hos01v s01 rfl, hop0v p0 rfl, hop1v p1 rfl, hop2v p2 rfl,
                          hsa0v, hsc0v, hsa1v, hsc1v, hsa2v, hsc2v]
                        rfl
                      have hzero_iff : u384Val dot.mag = 0 ↔ s384Val dot = 0 := by
                        unfold s384Val
                        cases dot.neg <;> simp
                      rw [← hdot_val]
                      exact decide_eq_decide.mpr hzero_iff

theorem gcd_u128_loop_spec (a b : U128) :
    ∃ g : U128, diophantine_reduce.gcd_u128_loop a b = ok g ∧ g.val = Nat.gcd a.val b.val := by
  by_cases hbz : b.val = 0
  · refine ⟨a, ?_, by simp [hbz]⟩
    change loop _ (a, b) = _
    rw [loop.eq_1]
    have hf : (b != 0#u128) = false := by simp [uscalar_eq_iff, hbz]
    simp [diophantine_reduce.gcd_u128_loop.body, hf]
  · obtain ⟨r, hr, hrv⟩ := spec_imp_exists (U128.rem_spec a (y := b) hbz)
    have hrlt : r.val < b.val := by rw [hrv]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hbz)
    obtain ⟨g, hg, hgv⟩ := gcd_u128_loop_spec b r
    refine ⟨g, ?_, ?_⟩
    · change loop _ (a, b) = _
      rw [loop.eq_1]
      have ht : (b != 0#u128) = true := by simp [bne_iff_ne, hbz]
      simp only [diophantine_reduce.gcd_u128_loop.body, ht, if_true, hr, bind_tc_ok]
      exact hg
    · rw [hgv, hrv, Nat.gcd_comm b.val, ← Nat.gcd_rec, Nat.gcd_comm]
termination_by b.val

theorem gcd_u128_spec (a b : U128) :
    ∃ g : U128, diophantine_reduce.gcd_u128 a b = ok g ∧ g.val = Nat.gcd a.val b.val :=
  gcd_u128_loop_spec a b

private lemma max_u128_spec (a b : U128) :
    ∃ m : U128, diophantine_reduce.max_u128 a b = ok m ∧ m.val = max a.val b.val := by
  unfold diophantine_reduce.max_u128
  by_cases h : b.val ≤ a.val
  · have hge : a ≥ b := by simpa [ge_iff_le, UScalar.le_equiv] using h
    exact ⟨a, by simp [hge], by omega⟩
  · have hge : ¬ (a ≥ b) := by simpa [ge_iff_le, UScalar.le_equiv] using h
    exact ⟨b, by simp [hge], by omega⟩

private lemma u128_tryMk_some (n : ℕ) {z : U128}
    (h : Option.ofResult (UScalar.tryMk .U128 n) = some z) : z.val = n := by
  have spec := UScalar.tryMk_eq .U128 n
  cases he : UScalar.tryMk .U128 n <;> rw [he] at h spec <;> cases h
  exact spec.1

lemma u128_checked_add_some {x y z : U128} (h : U128.checked_add x y = some z) :
    z.val = x.val + y.val := u128_tryMk_some _ h

lemma u128_checked_mul_some {x y z : U128} (h : U128.checked_mul x y = some z) :
    z.val = x.val * y.val := u128_tryMk_some _ h

/-! ## Section 3: End-to-End Soundness of Extracted Rust `verify_short_relation_height_transfer` -/

private lemma short_relation_tail_sound
    (c a : Array I128 3#usize) (h_gamma_caps : Array U128 3#usize)
    (a_inf_cap max_eta_height_sum : U128)
    (verified : diophantine_reduce.VerifiedShortRelationTransfer)
    (hc_nz : i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0 ∨ i128Arr3 c 2 ≠ 0)
    (htail :
      (do
        let i3 ← Array.index_usize a 2#usize
        if i3 = 0#i128 then ok CertVerdict.Reject
        else if a_inf_cap = 0#u128 then ok CertVerdict.Reject
        else do
          let i4 ← Array.index_usize a 0#usize
          let a0_abs ← diophantine_reduce.abs_i128_u128 i4
          let i5 ← Array.index_usize a 1#usize
          let a1_abs ← diophantine_reduce.abs_i128_u128 i5
          let a2_abs ← diophantine_reduce.abs_i128_u128 i3
          let i6 ← diophantine_reduce.gcd_u128 a0_abs a1_abs
          let g ← diophantine_reduce.gcd_u128 i6 a2_abs
          if g != 1#u128 then ok CertVerdict.Reject
          else do
            let cv ← diophantine_reduce.dot3_eq_zero_s384 a c
            match cv with
            | CertVerdict.Accept b =>
                if b then do
                  let i7 ← diophantine_reduce.max_u128 a0_abs a1_abs
                  let a_inf ← diophantine_reduce.max_u128 i7 a2_abs
                  if a_inf > a_inf_cap then ok CertVerdict.Reject
                  else do
                    let i8 ← Array.index_usize h_gamma_caps 0#usize
                    let i9 ← Array.index_usize h_gamma_caps 1#usize
                    let o ← lift (U128.checked_add i8 i9)
                    match o with
                    | none => ok CertVerdict.Overflow
                    | some h12 => do
                        let i10 ← Array.index_usize h_gamma_caps 2#usize
                        let o1 ← lift (U128.checked_mul i10 2#u128)
                        match o1 with
                        | none => ok CertVerdict.Overflow
                        | some h3_2 => do
                            let o2 ← lift (U128.checked_add h12 h3_2)
                            match o2 with
                            | none => ok CertVerdict.Overflow
                            | some double_pivot_base_sum => do
                                let o3 ← lift (U128.checked_mul a_inf double_pivot_base_sum)
                                match o3 with
                                | none => ok CertVerdict.Overflow
                                | some eta_bound =>
                                    if eta_bound > max_eta_height_sum then
                                      ok CertVerdict.Reject
                                    else
                                      ok (CertVerdict.Accept
                                        { c, a, h_gamma_caps,
                                          a_inf_norm := a_inf,
                                          double_pivot_base_sum,
                                          eta_height_sum_bound := eta_bound })
                else ok CertVerdict.Reject
            | CertVerdict.Reject => ok CertVerdict.Reject
            | CertVerdict.Overflow => ok CertVerdict.Overflow) =
      ok (CertVerdict.Accept verified)) :
    verified.c = c ∧
    verified.a = a ∧
    verified.h_gamma_caps = h_gamma_caps ∧
    i128Arr3 a 2 ≠ 0 ∧
    Nat.gcd (Nat.gcd (i128Arr3 a 0).natAbs (i128Arr3 a 1).natAbs) (i128Arr3 a 2).natAbs = 1 ∧
    i128Arr3 a 0 * i128Arr3 c 0 + i128Arr3 a 1 * i128Arr3 c 1 + i128Arr3 a 2 * i128Arr3 c 2 = 0 ∧
    (i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0) ∧
    verified.a_inf_norm.val = vecInfNorm (i128Arr3 a) ∧
    verified.a_inf_norm.val ≤ a_inf_cap.val ∧
    verified.double_pivot_base_sum.val = u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2 ∧
    verified.eta_height_sum_bound.val = vecInfNorm (i128Arr3 a) *
      (u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2) ∧
    verified.eta_height_sum_bound.val ≤ max_eta_height_sum.val := by
  simp only [arr3_i128_index_ok a 2#usize (by decide), UScalar.ofNatCore_val_eq, bind_tc_ok] at htail
  by_cases ha2z : a.val[2]?.getD 0#i128 = 0#i128
  · rw [if_pos ha2z] at htail; cases htail
  rw [if_neg ha2z] at htail
  by_cases hcapz : a_inf_cap = 0#u128
  · rw [if_pos hcapz] at htail; cases htail
  rw [if_neg hcapz] at htail
  obtain ⟨a0_abs, ha0, ha0v⟩ := diophantine_abs_i128_u128_spec (a.val[0]?.getD 0#i128)
  obtain ⟨a1_abs, ha1, ha1v⟩ := diophantine_abs_i128_u128_spec (a.val[1]?.getD 0#i128)
  obtain ⟨a2_abs, ha2, ha2v⟩ := diophantine_abs_i128_u128_spec (a.val[2]?.getD 0#i128)
  obtain ⟨g01, hg01, hg01v⟩ := gcd_u128_spec a0_abs a1_abs
  obtain ⟨g, hg, hgv⟩ := gcd_u128_spec g01 a2_abs
  simp only [arr3_i128_index_ok a 0#usize (by decide), arr3_i128_index_ok a 1#usize (by decide),
    UScalar.ofNatCore_val_eq, ha0, ha1, ha2, hg01, hg, bind_tc_ok] at htail
  by_cases hgn1 : g != 1#u128
  · simp [hgn1] at htail
  rw [if_neg hgn1] at htail
  cases hcv : diophantine_reduce.dot3_eq_zero_s384 a c with
  | fail e => simp [hcv] at htail
  | div => simp [hcv] at htail
  | ok cv =>
      rw [hcv, bind_tc_ok] at htail
      cases cv with
      | Reject => simp at htail
      | Overflow => simp at htail
      | Accept b =>
          dsimp only at htail
          by_cases hb : b = false
          · simp [hb] at htail
          have hbt : b = true := by cases b <;> simp_all
          subst hbt
          rw [if_pos rfl] at htail
          obtain ⟨m01, hm01, hm01v⟩ := max_u128_spec a0_abs a1_abs
          obtain ⟨a_inf, hainf, hainfv⟩ := max_u128_spec m01 a2_abs
          simp only [hm01, hainf, bind_tc_ok] at htail
          by_cases hgt : a_inf > a_inf_cap
          · simp [hgt] at htail
          rw [if_neg hgt] at htail
          simp only [arr3_u128_index_ok h_gamma_caps 0#usize (by decide),
            arr3_u128_index_ok h_gamma_caps 1#usize (by decide), UScalar.ofNatCore_val_eq, lift, bind_tc_ok] at htail
          cases ho : U128.checked_add (h_gamma_caps.val[0]?.getD 0#u128) (h_gamma_caps.val[1]?.getD 0#u128) with
          | none => rw [ho] at htail; cases htail
          | some h12 =>
              rw [ho] at htail
              simp only [arr3_u128_index_ok h_gamma_caps 2#usize (by decide), UScalar.ofNatCore_val_eq, bind_tc_ok] at htail
              cases ho1 : U128.checked_mul (h_gamma_caps.val[2]?.getD 0#u128) 2#u128 with
              | none => rw [ho1] at htail; cases htail
              | some h3_2 =>
                  rw [ho1] at htail
                  dsimp only at htail
                  cases ho2 : U128.checked_add h12 h3_2 with
                  | none => rw [ho2] at htail; cases htail
                  | some dp_sum =>
                      rw [ho2] at htail
                      dsimp only at htail
                      cases ho3 : U128.checked_mul a_inf dp_sum with
                      | none => rw [ho3] at htail; cases htail
                      | some eta_b =>
                          rw [ho3] at htail
                          dsimp only at htail
                          by_cases heta_gt : eta_b > max_eta_height_sum
                          · rw [if_pos heta_gt] at htail; cases htail
                          rw [if_neg heta_gt] at htail
                          injection htail with hacc
                          injection hacc with hver
                          have ha2_nz : i128Arr3 a 2 ≠ 0 := by
                            intro hz
                            apply ha2z
                            apply IScalar.eq_of_val_eq
                            exact hz
                          have hdot : i128Arr3 a 0 * i128Arr3 c 0 + i128Arr3 a 1 * i128Arr3 c 1 +
                              i128Arr3 a 2 * i128Arr3 c 2 = 0 := by
                            have hdot_dec := dot3_eq_zero_s384_sound a c true hcv
                            exact of_decide_eq_true hdot_dec.symm
                          have hc01 : i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0 := by
                            by_contra hboth
                            push Not at hboth
                            rw [hboth.1, hboth.2] at hdot
                            have hc2 : i128Arr3 c 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha2_nz
                            rcases hc_nz with h | h | h <;> simp_all
                          have ha0_nat : a0_abs.val = (i128Arr3 a 0).natAbs := by
                            dsimp only [i128Arr3, Fin.val_zero]
                            exact Int.ofNat.inj (ha0v.trans (Int.natCast_natAbs _).symm)
                          have ha1_nat : a1_abs.val = (i128Arr3 a 1).natAbs := by
                            dsimp only [i128Arr3, Fin.val_one]
                            exact Int.ofNat.inj (ha1v.trans (Int.natCast_natAbs _).symm)
                          have ha2_nat : a2_abs.val = (i128Arr3 a 2).natAbs := by
                            dsimp only [i128Arr3, Fin.val_two]
                            exact Int.ofNat.inj (ha2v.trans (Int.natCast_natAbs _).symm)
                          have hg1 : g.val = 1 := by
                            simpa [bne_iff_ne, uscalar_eq_iff] using hgn1
                          have hprim : Nat.gcd (Nat.gcd (i128Arr3 a 0).natAbs (i128Arr3 a 1).natAbs)
                              (i128Arr3 a 2).natAbs = 1 := by
                            rw [← ha0_nat, ← ha1_nat, ← ha2_nat, ← hg01v, ← hgv, hg1]
                          have hainf_eq : a_inf.val = vecInfNorm (i128Arr3 a) := by
                            unfold vecInfNorm
                            rw [hainfv, hm01v, ha0_nat, ha1_nat, ha2_nat, max_assoc]
                          have hainf_le : a_inf.val ≤ a_inf_cap.val := by
                            have : ¬ (a_inf_cap.val < a_inf.val) := by
                              simpa [gt_iff_lt, UScalar.lt_equiv] using hgt
                            omega
                          have hh12v := u128_checked_add_some ho
                          have hh32v := u128_checked_mul_some ho1
                          have hdpv := u128_checked_add_some ho2
                          have hetav := u128_checked_mul_some ho3
                          have heta_le : eta_b.val ≤ max_eta_height_sum.val := by
                            have : ¬ (max_eta_height_sum.val < eta_b.val) := by
                              simpa [gt_iff_lt, UScalar.lt_equiv] using heta_gt
                            omega
                          subst hver
                          refine ⟨rfl, rfl, rfl, ha2_nz, hprim, hdot, hc01, hainf_eq, hainf_le, ?_, ?_, heta_le⟩
                          · rw [hdpv, hh12v, hh32v]
                            dsimp only [u128Arr3, Fin.val_zero, Fin.val_one, Fin.val_two]
                            simp only [UScalar.ofNatCore_val_eq]
                            ring
                          · rw [hetav, hainf_eq, hdpv, hh12v, hh32v]
                            dsimp only [u128Arr3, Fin.val_zero, Fin.val_one, Fin.val_two]
                            simp only [UScalar.ofNatCore_val_eq]
                            ring

/-- **End-to-End Aeneas Soundness of Extracted Rust `verify_short_relation_height_transfer`:**
Whenever the extracted Rust kernel accepts `(c, a, h_gamma_caps, a_inf_cap, max_eta_height_sum)`
returning `verified`:
1. The accepted payload echoes the exact checked inputs `verified.c = c`, `verified.a = a`,
   and `verified.h_gamma_caps = h_gamma_caps`, with exact `a_inf_norm`, `double_pivot_base_sum`,
   and `eta_height_sum_bound` satisfying the requested caps;
2. `verified.a` is primitive with `a_2 ≠ 0`, `(c_0, c_1) ≠ (0, 0)`, and `a · c = 0` holds in `ℤ`;
3. Unconditionally (without height-cap premises), for every field `K` and arbitrary nonzero
   elements `g_1, g_2, g_3 : K`, the exact algebraic power reduction
   `η_1^{c_0} η_2^{c_1} = (g_1^{c_0} g_2^{c_1} g_3^{c_2})^{a_2}` holds;
4. For every `RealLogSpec S` and nonzero rational bases `g_1, g_2, g_3 : ℚ` bounded by
   `verified.h_gamma_caps`, the double-pivot height sum `h(η_1) + h(η_2)` is bounded by
   `verified.eta_height_sum_bound ≤ max_eta_height_sum`. -/
theorem rust_verify_short_relation_height_transfer_sound
    (c a : Array I128 3#usize) (h_gamma_caps : Array U128 3#usize)
    (a_inf_cap max_eta_height_sum : U128)
    (verified : diophantine_reduce.VerifiedShortRelationTransfer)
    (hacc : diophantine_reduce.verify_short_relation_height_transfer
      c a h_gamma_caps a_inf_cap max_eta_height_sum = ok (CertVerdict.Accept verified)) :
    verified.c = c ∧
    verified.a = a ∧
    verified.h_gamma_caps = h_gamma_caps ∧
    i128Arr3 verified.a 2 ≠ 0 ∧
    Nat.gcd (Nat.gcd (i128Arr3 verified.a 0).natAbs (i128Arr3 verified.a 1).natAbs) (i128Arr3 verified.a 2).natAbs = 1 ∧
    i128Arr3 verified.a 0 * i128Arr3 verified.c 0 + i128Arr3 verified.a 1 * i128Arr3 verified.c 1 +
      i128Arr3 verified.a 2 * i128Arr3 verified.c 2 = 0 ∧
    (i128Arr3 verified.c 0 ≠ 0 ∨ i128Arr3 verified.c 1 ≠ 0) ∧
    verified.a_inf_norm.val = vecInfNorm (i128Arr3 verified.a) ∧
    verified.a_inf_norm.val ≤ a_inf_cap.val ∧
    verified.double_pivot_base_sum.val =
      u128Arr3 verified.h_gamma_caps 0 + u128Arr3 verified.h_gamma_caps 1 + 2 * u128Arr3 verified.h_gamma_caps 2 ∧
    verified.eta_height_sum_bound.val ≤ max_eta_height_sum.val ∧
    (∀ {K : Type*} [Field K] (g1 g2 g3 : K), g1 ≠ 0 → g2 ≠ 0 → g3 ≠ 0 →
      (g1 ^ i128Arr3 verified.a 2 * g3 ^ (-i128Arr3 verified.a 0)) ^ i128Arr3 verified.c 0 *
        (g2 ^ i128Arr3 verified.a 2 * g3 ^ (-i128Arr3 verified.a 1)) ^ i128Arr3 verified.c 1 =
        (g1 ^ i128Arr3 verified.c 0 * g2 ^ i128Arr3 verified.c 1 * g3 ^ i128Arr3 verified.c 2) ^
          i128Arr3 verified.a 2) ∧
    (∀ (S : RealLogSpec) (g1 g2 g3 : ℚ), g1 ≠ 0 → g2 ≠ 0 → g3 ≠ 0 →
      ratHeight S g1 ≤ (u128Arr3 verified.h_gamma_caps 0 : ℝ) →
      ratHeight S g2 ≤ (u128Arr3 verified.h_gamma_caps 1 : ℝ) →
      ratHeight S g3 ≤ (u128Arr3 verified.h_gamma_caps 2 : ℝ) →
      ratHeight S (g1 ^ i128Arr3 verified.a 2 * g3 ^ (-i128Arr3 verified.a 0)) +
        ratHeight S (g2 ^ i128Arr3 verified.a 2 * g3 ^ (-i128Arr3 verified.a 1)) ≤
        (verified.eta_height_sum_bound.val : ℝ)) := by
  have hcore :
      verified.c = c ∧
      verified.a = a ∧
      verified.h_gamma_caps = h_gamma_caps ∧
      i128Arr3 a 2 ≠ 0 ∧
      Nat.gcd (Nat.gcd (i128Arr3 a 0).natAbs (i128Arr3 a 1).natAbs) (i128Arr3 a 2).natAbs = 1 ∧
      i128Arr3 a 0 * i128Arr3 c 0 + i128Arr3 a 1 * i128Arr3 c 1 + i128Arr3 a 2 * i128Arr3 c 2 = 0 ∧
      (i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0) ∧
      verified.a_inf_norm.val = vecInfNorm (i128Arr3 a) ∧
      verified.a_inf_norm.val ≤ a_inf_cap.val ∧
      verified.double_pivot_base_sum.val = u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2 ∧
      verified.eta_height_sum_bound.val = vecInfNorm (i128Arr3 a) *
        (u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2) ∧
      verified.eta_height_sum_bound.val ≤ max_eta_height_sum.val := by
    simp only [diophantine_reduce.verify_short_relation_height_transfer,
      arr3_i128_index_ok c 0#usize (by decide), UScalar.ofNatCore_val_eq, bind_tc_ok] at hacc
    by_cases hc0 : c.val[0]?.getD 0#i128 = 0#i128
    · rw [if_pos hc0] at hacc
      simp only [arr3_i128_index_ok c 1#usize (by decide), UScalar.ofNatCore_val_eq, bind_tc_ok] at hacc
      by_cases hc1 : c.val[1]?.getD 0#i128 = 0#i128
      · rw [if_pos hc1] at hacc
        simp only [arr3_i128_index_ok c 2#usize (by decide), UScalar.ofNatCore_val_eq, bind_tc_ok] at hacc
        by_cases hc2 : c.val[2]?.getD 0#i128 = 0#i128
        · rw [if_pos hc2] at hacc; cases hacc
        rw [if_neg hc2] at hacc
        have hcnz : i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0 ∨ i128Arr3 c 2 ≠ 0 := by
          right; right; intro hz; exact hc2 (IScalar.eq_of_val_eq hz)
        exact short_relation_tail_sound c a h_gamma_caps a_inf_cap max_eta_height_sum verified hcnz hacc
      · rw [if_neg hc1] at hacc
        have hcnz : i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0 ∨ i128Arr3 c 2 ≠ 0 := by
          right; left; intro hz; exact hc1 (IScalar.eq_of_val_eq hz)
        exact short_relation_tail_sound c a h_gamma_caps a_inf_cap max_eta_height_sum verified hcnz hacc
    · rw [if_neg hc0] at hacc
      have hcnz : i128Arr3 c 0 ≠ 0 ∨ i128Arr3 c 1 ≠ 0 ∨ i128Arr3 c 2 ≠ 0 := by
        left; intro hz; exact hc0 (IScalar.eq_of_val_eq hz)
      exact short_relation_tail_sound c a h_gamma_caps a_inf_cap max_eta_height_sum verified hcnz hacc
  rcases hcore with ⟨hvc, hva, hvh, ha2, hprim, hdot, hc01, hainf, hainf_le, hdp_eq, heta_eq, heta_le⟩
  refine ⟨hvc, hva, hvh, ?_, ?_, ?_, ?_, ?_, hainf_le, ?_, heta_le, ?_, ?_⟩
  · simpa [hva] using ha2
  · simpa [hva] using hprim
  · simpa [hva, hvc] using hdot
  · simpa [hvc] using hc01
  · simpa [hva] using hainf
  · simpa [hvh] using hdp_eq
  · intro K _ g1 g2 g3 _ _ hg3
    rw [hva, hvc]
    have h3_exp : (-i128Arr3 a 0) * i128Arr3 c 0 + (-i128Arr3 a 1) * i128Arr3 c 1 =
        i128Arr3 c 2 * i128Arr3 a 2 := by linarith
    rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow]
    simp only [← zpow_mul]
    rw [show g1 ^ (i128Arr3 a 2 * i128Arr3 c 0) * g3 ^ (-i128Arr3 a 0 * i128Arr3 c 0) *
          (g2 ^ (i128Arr3 a 2 * i128Arr3 c 1) * g3 ^ (-i128Arr3 a 1 * i128Arr3 c 1)) =
        g1 ^ (i128Arr3 c 0 * i128Arr3 a 2) * g2 ^ (i128Arr3 c 1 * i128Arr3 a 2) *
          (g3 ^ (-i128Arr3 a 0 * i128Arr3 c 0) * g3 ^ (-i128Arr3 a 1 * i128Arr3 c 1)) by
      rw [mul_comm (i128Arr3 a 2) (i128Arr3 c 0), mul_comm (i128Arr3 a 2) (i128Arr3 c 1)]; ring]
    rw [← zpow_add₀ hg3, h3_exp]
  · intro S g1 g2 g3 hg1 hg2 hg3 hh1 hh2 hh3
    rw [hvh] at hh1 hh2 hh3
    rw [hva]
    have htr := double_pivot_height_transfer S (i128Arr3 a) g1 g2 g3 hg1 hg2 hg3
    have hA_nn : (0 : ℝ) ≤ (vecInfNorm (i128Arr3 a) : ℝ) := Nat.cast_nonneg _
    have hsum_le : ratHeight S g1 + ratHeight S g2 + 2 * ratHeight S g3 ≤
        ((u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2 : ℕ) : ℝ) := by
      push_cast; linarith
    calc ratHeight S (g1 ^ i128Arr3 a 2 * g3 ^ (-i128Arr3 a 0)) +
          ratHeight S (g2 ^ i128Arr3 a 2 * g3 ^ (-i128Arr3 a 1))
        ≤ (vecInfNorm (i128Arr3 a) : ℝ) * (ratHeight S g1 + ratHeight S g2 + 2 * ratHeight S g3) := htr
      _ ≤ (vecInfNorm (i128Arr3 a) : ℝ) *
            ((u128Arr3 h_gamma_caps 0 + u128Arr3 h_gamma_caps 1 + 2 * u128Arr3 h_gamma_caps 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le hA_nn
      _ = (verified.eta_height_sum_bound.val : ℝ) := by
            rw [heta_eq]; push_cast; ring

/-! ## Section 4: End-to-End Soundness of Extracted Rust `verify_five_prime_r4_closure_budget` -/

private lemma sq_step {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ a ^ 2) (hx : a ≤ x) :
    b ≤ x ^ 2 :=
  hb.trans (pow_le_pow_left₀ ha hx 2)

/-- Exact 20-step truncated rational squaring proof of `S.L 2 < 693148 / 1000000`
for every 2-axiom `Complex`-free `RealLogSpec S` (zero extra axioms, zero `Complex`). -/
theorem realLogSpec_L2_lt_693148 (S : RealLogSpec) :
    S.L 2 < (693148 : ℝ) / 1000000 := by
  let r : ℝ := (10000006610374 : ℝ) / 10000000000000
  have hr_pos : 0 < r := by positivity
  have h0  : (10000006610374 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 0) := by norm_num [r]
  have h1  : (10000013220752 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 1) := by
    rw [show (2 ^ 1 : ℕ) = 2 ^ 0 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h0
  have h2  : (10000026441521 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 2) := by
    rw [show (2 ^ 2 : ℕ) = 2 ^ 1 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h1
  have h3  : (10000052883111 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 3) := by
    rw [show (2 ^ 3 : ℕ) = 2 ^ 2 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h2
  have h4  : (10000105766501 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 4) := by
    rw [show (2 ^ 4 : ℕ) = 2 ^ 3 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h3
  have h5  : (10000211534120 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 5) := by
    rw [show (2 ^ 5 : ℕ) = 2 ^ 4 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h4
  have h6  : (10000423072714 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 6) := by
    rw [show (2 ^ 6 : ℕ) = 2 ^ 5 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h5
  have h7  : (10000846163327 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 7) := by
    rw [show (2 ^ 7 : ℕ) = 2 ^ 6 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h6
  have h8  : (10001692398253 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 8) := by
    rw [show (2 ^ 8 : ℕ) = 2 ^ 7 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h7
  have h9  : (10003385082927 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 9) := by
    rw [show (2 ^ 9 : ℕ) = 2 ^ 8 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h8
  have h10 : (10006771311732 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 10) := by
    rw [show (2 ^ 10 : ℕ) = 2 ^ 9 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h9
  have h11 : (10013547208530 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 11) := by
    rw [show (2 ^ 11 : ℕ) = 2 ^ 10 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h10
  have h12 : (10027112769745 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 12) := by
    rw [show (2 ^ 12 : ℕ) = 2 ^ 11 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h11
  have h13 : (10054299049718 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 13) := by
    rw [show (2 ^ 13 : ℕ) = 2 ^ 12 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h12
  have h14 : (10108892938116 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 14) := by
    rw [show (2 ^ 14 : ℕ) = 2 ^ 13 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h13
  have h15 : (10218971643429 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 15) := by
    rw [show (2 ^ 15 : ℕ) = 2 ^ 14 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h14
  have h16 : (10442738144920 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 16) := by
    rw [show (2 ^ 16 : ℕ) = 2 ^ 15 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h15
  have h17 : (10905077996336 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 17) := by
    rw [show (2 ^ 17 : ℕ) = 2 ^ 16 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h16
  have h18 : (11892072610617 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 18) := by
    rw [show (2 ^ 18 : ℕ) = 2 ^ 17 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h17
  have h19 : (14142139097618 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 19) := by
    rw [show (2 ^ 19 : ℕ) = 2 ^ 18 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h18
  have h20 : (20000009825637 : ℝ) / 10000000000000 ≤ r ^ (2 ^ 20) := by
    rw [show (2 ^ 20 : ℕ) = 2 ^ 19 * 2 by decide, pow_mul]
    exact sq_step (by positivity) (by norm_num) h19
  have h2_lt : (2 : ℝ) < r ^ (2 ^ 20) := lt_of_lt_of_le (by norm_num) h20
  have hL2_lt : S.L 2 < S.L (r ^ (2 ^ 20)) := S.strictMonoOn_pos (by norm_num) h2_lt
  rw [S.map_pow hr_pos (2 ^ 20)] at hL2_lt
  have hLr : S.L r ≤ r - 1 := S.le_sub_one hr_pos
  have hbound : ((2 ^ 20 : ℕ) : ℝ) * (r - 1) < (693148 : ℝ) / 1000000 := by
    dsimp only [r]; norm_num
  have hpow_nn : (0 : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((2 ^ 20 : ℕ) : ℝ) * S.L r ≤ ((2 ^ 20 : ℕ) : ℝ) * (r - 1) :=
    mul_le_mul_of_nonneg_left hLr hpow_nn
  exact lt_trans (lt_of_lt_of_le hL2_lt hmul) hbound

private lemma exact_log_ratios_rust (S : RealLogSpec) :
    221 * S.L 2 < 65 * S.L 11 ∧
    221 * S.L 3 < 102 * S.L 11 ∧
    1072 * S.L 5 < 720 * S.L 11 ∧
    1072 * S.L 7 < 871 * S.L 11 := by
  have h2 : (17 : ℝ) * S.L 2 < 5 * S.L 11 := by
    have hlt := S.strictMonoOn_pos (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 17)
      (by norm_num : (2 : ℝ) ^ 17 < (11 : ℝ) ^ 5)
    rw [S.map_pow (by norm_num) 17, S.map_pow (by norm_num) 5] at hlt
    simpa using hlt
  have h3 : (13 : ℝ) * S.L 3 < 6 * S.L 11 := by
    have hlt := S.strictMonoOn_pos (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 13)
      (by norm_num : (3 : ℝ) ^ 13 < (11 : ℝ) ^ 6)
    rw [S.map_pow (by norm_num) 13, S.map_pow (by norm_num) 6] at hlt
    simpa using hlt
  have h5 : (67 : ℝ) * S.L 5 < 45 * S.L 11 := by
    have hlt := S.strictMonoOn_pos (by norm_num : (0 : ℝ) < (5 : ℝ) ^ 67)
      (by norm_num : (5 : ℝ) ^ 67 < (11 : ℝ) ^ 45)
    rw [S.map_pow (by norm_num) 67, S.map_pow (by norm_num) 45] at hlt
    simpa using hlt
  have h7 : (16 : ℝ) * S.L 7 < 13 * S.L 11 := by
    have hlt := S.strictMonoOn_pos (by norm_num : (0 : ℝ) < (7 : ℝ) ^ 16)
      (by norm_num : (7 : ℝ) ^ 16 < (11 : ℝ) ^ 13)
    rw [S.map_pow (by norm_num) 16, S.map_pow (by norm_num) 13] at hlt
    simpa using hlt
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Algebraic extraction of every exact arithmetic inequality certified when
`verify_five_prime_r4_closure_budget` returns `CertVerdict.Accept verified`. -/
theorem rust_verify_five_prime_r4_closure_budget_arith
    (w : diophantine_reduce.FivePrimeR4BudgetWitness)
    (verified : diophantine_reduce.VerifiedFivePrimeR4Closure)
    (hacc : diophantine_reduce.verify_five_prime_r4_closure_budget w =
      ok (CertVerdict.Accept verified)) :
    verified.a2_cap = w.a2_cap ∧
    verified.a3_cap = w.a3_cap ∧
    verified.a5_cap = w.a5_cap ∧
    verified.a7_cap = w.a7_cap ∧
    verified.e_cap = w.e_cap ∧
    verified.min_m = w.min_m ∧
    verified.ceiling_t = w.ceiling_t ∧
    2 ≤ u384Val w.min_m ∧
    64 ≤ u384Val w.ceiling_t ∧
    u384Val w.min_m ≤ u384Val w.ceiling_t ∧
    (let add_margin : Nat := if 64 ≤ u384Val w.min_m then 1 else 16
     65 * w.a2_cap.val + 102 * w.a3_cap.val + 221 * add_margin ≤ 221 * w.e_cap.val ∧
     720 * w.a5_cap.val + 871 * w.a7_cap.val + 1072 * add_margin ≤ 1072 * w.e_cap.val) ∧
    verified.c_eff.val = max (max (max w.a2_cap.val w.a3_cap.val) (max w.a5_cap.val w.a7_cap.val)) w.e_cap.val ∧
    verified.ceiling_bits.val ≤ 384 ∧
    u384Val w.ceiling_t < 2 ^ verified.ceiling_bits.val ∧
    verified.c_eff.val * (verified.ceiling_bits.val * 693148) ^ 4 <
      u384Val w.ceiling_t * 1000000000000000000000000 := by
  unfold diophantine_reduce.verify_five_prime_r4_closure_budget at hacc
  by_cases ha2 : w.a2_cap = 0#u128; · simp [ha2] at hacc
  rw [if_neg ha2] at hacc
  by_cases ha3 : w.a3_cap = 0#u128; · simp [ha3] at hacc
  rw [if_neg ha3] at hacc
  by_cases ha5 : w.a5_cap = 0#u128; · simp [ha5] at hacc
  rw [if_neg ha5] at hacc
  by_cases ha7 : w.a7_cap = 0#u128; · simp [ha7] at hacc
  rw [if_neg ha7] at hacc
  by_cases he : w.e_cap = 0#u128; · simp [he] at hacc
  rw [if_neg he] at hacc
  obtain ⟨u2, hu2, hu2v⟩ := u384_from_u64_spec 2#u64
  obtain ⟨o_min, ho_min, _, _, _, ho_min_lt, _, _⟩ := u384_cmp_spec w.min_m u2
  simp only [hu2, ho_min, bind_tc_ok] at hacc
  by_cases hmin_lt : o_min < 0#i8; · simp [hmin_lt] at hacc
  rw [if_neg hmin_lt] at hacc
  have hmin_ge2 : 2 ≤ u384Val w.min_m := by
    have : ¬ (u384Val w.min_m < u384Val u2) := fun h => hmin_lt (ho_min_lt.mpr h)
    rw [hu2v] at this; change ¬ (u384Val w.min_m < 2) at this; omega
  obtain ⟨u64, hu64, hu64v⟩ := u384_from_u64_spec 64#u64
  obtain ⟨o_ceil, ho_ceil, _, _, _, ho_ceil_lt, _, _⟩ := u384_cmp_spec w.ceiling_t u64
  simp only [hu64, ho_ceil, bind_tc_ok] at hacc
  by_cases hceil_lt : o_ceil < 0#i8; · simp [hceil_lt] at hacc
  rw [if_neg hceil_lt] at hacc
  have hceil_ge64 : 64 ≤ u384Val w.ceiling_t := by
    have : ¬ (u384Val w.ceiling_t < u384Val u64) := fun h => hceil_lt (ho_ceil_lt.mpr h)
    rw [hu64v] at this; change ¬ (u384Val w.ceiling_t < 64) at this; omega
  obtain ⟨o_mc, ho_mc, _, _, _, _, ho_mc_gt, _⟩ := u384_cmp_spec w.min_m w.ceiling_t
  simp only [ho_mc, bind_tc_ok] at hacc
  by_cases hmc_gt : o_mc > 0#i8; · simp [hmc_gt] at hacc
  rw [if_neg hmc_gt] at hacc
  have hmin_le_ceil : u384Val w.min_m ≤ u384Val w.ceiling_t := by
    have : ¬ (u384Val w.ceiling_t < u384Val w.min_m) := fun h => hmc_gt (ho_mc_gt.mpr h)
    omega
  obtain ⟨o_m64, ho_m64, _, _, _, _, _, ho_m64_ge⟩ := u384_cmp_spec w.min_m u64
  simp only [ho_m64, bind_tc_ok] at hacc
  let add_margin_u64 : U64 := if o_m64 ≥ 0#i8 then 1#u64 else 16#u64
  have hadd_margin_ok : (if o_m64 ≥ 0#i8 then ok 1#u64 else ok 16#u64) = ok add_margin_u64 := by
    by_cases h : o_m64 ≥ 0#i8 <;> simp [add_margin_u64, h]
  have hadd_margin_val : add_margin_u64.val = if 64 ≤ u384Val w.min_m then 1 else 16 := by
    dsimp only [add_margin_u64]
    have hiff : (o_m64 ≥ 0#i8) ↔ 64 ≤ u384Val w.min_m := by
      rw [ho_m64_ge, hu64v]; rfl
    by_cases h : 64 ≤ u384Val w.min_m
    · simp [hiff.mpr h, h]
    · simp [mt hiff.mp h, h]
  rw [hadd_margin_ok, bind_tc_ok] at hacc
  obtain ⟨ua2, hua2, hua2v⟩ := u384_from_u128_spec w.a2_cap
  obtain ⟨ot2, hot2, ht2some, _⟩ := u384_checked_mul_u64_spec ua2 65#u64
  simp only [hua2, hot2, bind_tc_ok] at hacc
  cases ot2 with
  | none => simp at hacc
  | some t2 =>
      obtain ⟨ua3, hua3, hua3v⟩ := u384_from_u128_spec w.a3_cap
      obtain ⟨ot3, hot3, ht3some, _⟩ := u384_checked_mul_u64_spec ua3 102#u64
      simp only [hua3, hot3, bind_tc_ok] at hacc
      cases ot3 with
      | none => simp at hacc
      | some t3 =>
          obtain ⟨os23, hos23, hs23some, _⟩ := u384_checked_add_spec t2 t3
          simp only [hos23, bind_tc_ok] at hacc
          cases os23 with
          | none => simp at hacc
          | some s23 =>
              have hm1_fit : (221#u64 : U64).val * add_margin_u64.val ≤ U64.max := by
                rw [hadd_margin_val, U64.max_eq]; split_ifs <;> norm_num
              obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (U64.mul_spec hm1_fit)
              obtain ⟨um1, hum1, hum1v⟩ := u384_from_u64_spec m1
              obtain ⟨olhs1, holhs1, hlhs1some, _⟩ := u384_checked_add_spec s23 um1
              simp only [hm1, hum1, holhs1, bind_tc_ok] at hacc
              cases olhs1 with
              | none => simp at hacc
              | some lhs1 =>
                  obtain ⟨ue, hue, huev⟩ := u384_from_u128_spec w.e_cap
                  obtain ⟨orhs1, horhs1, hrhs1some, _⟩ := u384_checked_mul_u64_spec ue 221#u64
                  simp only [hue, horhs1, bind_tc_ok] at hacc
                  cases orhs1 with
                  | none => simp at hacc
                  | some rhs1 =>
                      obtain ⟨o1, ho1, _, _, _, _, ho1_gt, _⟩ := u384_cmp_spec lhs1 rhs1
                      simp only [ho1, bind_tc_ok] at hacc
                      by_cases h1gt : o1 > 0#i8; · simp [h1gt] at hacc
                      rw [if_neg h1gt] at hacc
                      have hineq1 : 65 * w.a2_cap.val + 102 * w.a3_cap.val +
                          221 * (if 64 ≤ u384Val w.min_m then 1 else 16) ≤ 221 * w.e_cap.val := by
                        have hle : u384Val lhs1 ≤ u384Val rhs1 := by
                          have : ¬ (u384Val rhs1 < u384Val lhs1) := fun h => h1gt (ho1_gt.mpr h)
                          omega
                        rw [hlhs1some lhs1 rfl, hs23some s23 rfl, ht2some t2 rfl, ht3some t3 rfl,
                          hua2v, hua3v, hum1v, hm1v, hadd_margin_val, hrhs1some rhs1 rfl, huev] at hle
                        simp only [UScalar.ofNatCore_val_eq] at hle
                        linarith
                      obtain ⟨ua5, hua5, hua5v⟩ := u384_from_u128_spec w.a5_cap
                      obtain ⟨ot5, hot5, ht5some, _⟩ := u384_checked_mul_u64_spec ua5 720#u64
                      simp only [hua5, hot5, bind_tc_ok] at hacc
                      cases ot5 with
                      | none => simp at hacc
                      | some t5 =>
                          obtain ⟨ua7, hua7, hua7v⟩ := u384_from_u128_spec w.a7_cap
                          obtain ⟨ot7, hot7, ht7some, _⟩ := u384_checked_mul_u64_spec ua7 871#u64
                          simp only [hua7, hot7, bind_tc_ok] at hacc
                          cases ot7 with
                          | none => simp at hacc
                          | some t7 =>
                              obtain ⟨os57, hos57, hs57some, _⟩ := u384_checked_add_spec t5 t7
                              simp only [hos57, bind_tc_ok] at hacc
                              cases os57 with
                              | none => simp at hacc
                              | some s57 =>
                                  have hm2_fit : (1072#u64 : U64).val * add_margin_u64.val ≤ U64.max := by
                                    rw [hadd_margin_val, U64.max_eq]; split_ifs <;> norm_num
                                  obtain ⟨m2, hm2, hm2v⟩ := spec_imp_exists (U64.mul_spec hm2_fit)
                                  obtain ⟨um2, hum2, hum2v⟩ := u384_from_u64_spec m2
                                  obtain ⟨olhs2, holhs2, hlhs2some, _⟩ := u384_checked_add_spec s57 um2
                                  simp only [hm2, hum2, holhs2, bind_tc_ok] at hacc
                                  cases olhs2 with
                                  | none => simp at hacc
                                  | some lhs2 =>
                                      obtain ⟨orhs2, horhs2, hrhs2some, _⟩ := u384_checked_mul_u64_spec ue 1072#u64
                                      simp only [horhs2, bind_tc_ok] at hacc
                                      cases orhs2 with
                                      | none => simp at hacc
                                      | some rhs2 =>
                                          obtain ⟨o2, ho2, _, _, _, _, ho2_gt, _⟩ := u384_cmp_spec lhs2 rhs2
                                          simp only [ho2, bind_tc_ok] at hacc
                                          by_cases h2gt : o2 > 0#i8; · simp [h2gt] at hacc
                                          rw [if_neg h2gt] at hacc
                                          have hineq2 : 720 * w.a5_cap.val + 871 * w.a7_cap.val +
                                              1072 * (if 64 ≤ u384Val w.min_m then 1 else 16) ≤ 1072 * w.e_cap.val := by
                                            have hle : u384Val lhs2 ≤ u384Val rhs2 := by
                                              have : ¬ (u384Val rhs2 < u384Val lhs2) := fun h => h2gt (ho2_gt.mpr h)
                                              omega
                                            rw [hlhs2some lhs2 rfl, hs57some s57 rfl, ht5some t5 rfl, ht7some t7 rfl,
                                              hua5v, hua7v, hum2v, hm2v, hadd_margin_val, hrhs2some rhs2 rfl, huev] at hle
                                            simp only [UScalar.ofNatCore_val_eq] at hle
                                            linarith
                                          obtain ⟨mx1, hmx1, hmx1v⟩ := max_u128_spec w.a2_cap w.a3_cap
                                          obtain ⟨mx2, hmx2, hmx2v⟩ := max_u128_spec w.a5_cap w.a7_cap
                                          obtain ⟨mx3, hmx3, hmx3v⟩ := max_u128_spec mx1 mx2
                                          obtain ⟨ceff, hceff, hceffv⟩ := max_u128_spec mx3 w.e_cap
                                          obtain ⟨bits, hbits, hbits_le, hbits_lt⟩ := bit_len_u384_spec w.ceiling_t
                                          have hbits_u64 : (UScalar.cast .U64 bits).val = bits.val := by
                                            rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
                                            simp only [UScalarTy.U64_numBits_eq]; omega
                                          have hlog_fit : (UScalar.cast .U64 bits).val * (693148#u64 : U64).val ≤ U64.max := by
                                            rw [hbits_u64, U64.max_eq]; change bits.val * 693148 ≤ _; omega
                                          obtain ⟨lhn64, hlhn64, hlhn64v⟩ := spec_imp_exists (U64.mul_spec hlog_fit)
                                          obtain ⟨lhn, hlhn, hlhnv⟩ := u384_from_u64_spec lhn64
                                          obtain ⟨ol2, hol2, hl2some, _⟩ := u384_checked_mul_spec lhn lhn
                                          simp only [hmx1, hmx2, hmx3, hceff, hbits, lift, hlhn64, hlhn, hol2, bind_tc_ok] at hacc
                                          cases ol2 with
                                          | none => simp at hacc
                                          | some l2 =>
                                              obtain ⟨ol4, hol4, hl4some, _⟩ := u384_checked_mul_spec l2 l2
                                              simp only [hol4, bind_tc_ok] at hacc
                                              cases ol4 with
                                              | none => simp at hacc
                                              | some l4 =>
                                                  obtain ⟨uceff, huceff, huceffv⟩ := u384_from_u128_spec ceff
                                                  obtain ⟨olhs, holhs, hlhssome, _⟩ := u384_checked_mul_spec uceff l4
                                                  simp only [huceff, holhs, bind_tc_ok] at hacc
                                                  cases olhs with
                                                  | none => simp at hacc
                                                  | some lhs =>
                                                      obtain ⟨uden4, huden4, huden4v⟩ :=
                                                        u384_from_u128_spec 1000000000000000000000000#u128
                                                      obtain ⟨orhs, horhs, hrhssome, hrhsnone⟩ :=
                                                        u384_checked_mul_spec w.ceiling_t uden4
                                                      simp only [huden4, horhs, bind_tc_ok] at hacc
                                                      have hlhs_eq : u384Val lhs = ceff.val * (bits.val * 693148) ^ 4 := by
                                                        rw [hlhssome lhs rfl, huceffv, hl4some l4 rfl, hl2some l2 rfl,
                                                          hlhnv, hlhn64v, hbits_u64]
                                                        simp only [UScalar.ofNatCore_val_eq]
                                                        ring
                                                      have hbarrier : ceff.val * (bits.val * 693148) ^ 4 <
                                                          u384Val w.ceiling_t * 1000000000000000000000000 := by
                                                        cases orhs with
                                                        | none =>
                                                            have hge : 2 ^ 384 ≤ u384Val w.ceiling_t * u384Val uden4 :=
                                                              hrhsnone.mp rfl
                                                            have hlt : u384Val lhs < 2 ^ 384 := u384Val_lt lhs
                                                            rw [hlhs_eq] at hlt
                                                            rw [huden4v] at hge
                                                            simp only [UScalar.ofNatCore_val_eq] at hge
                                                            omega
                                                        | some rhs =>
                                                            obtain ⟨ocmp, hocmp, _, _, _, hocmp_lt, _, _⟩ :=
                                                              u384_cmp_spec lhs rhs
                                                            simp only [hocmp, bind_tc_ok] at hacc
                                                            by_cases hpass : ocmp < 0#i8
                                                            · have hlt := hocmp_lt.mp hpass
                                                              rw [hlhs_eq, hrhssome rhs rfl, huden4v] at hlt
                                                              simpa using hlt
                                                            · simp [hpass] at hacc
                                                      cases orhs with
                                                      | none =>
                                                          dsimp only at hacc
                                                          injection hacc with h1
                                                          injection h1 with hver
                                                          subst hver
                                                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                                            hmin_ge2, hceil_ge64, hmin_le_ceil,
                                                            ⟨hineq1, hineq2⟩,
                                                            by rw [hceffv, hmx3v, hmx1v, hmx2v],
                                                            hbits_le, hbits_lt, hbarrier⟩
                                                      | some rhs =>
                                                          obtain ⟨ocmp, hocmp, _, _, _, _, _, _⟩ := u384_cmp_spec lhs rhs
                                                          simp only [hocmp, bind_tc_ok] at hacc
                                                          by_cases hpass : ocmp < 0#i8
                                                          · simp only [hpass, decide_true, if_true] at hacc
                                                            injection hacc with h1
                                                            injection h1 with hver
                                                            subst hver
                                                            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                                              hmin_ge2, hceil_ge64, hmin_le_ceil,
                                                              ⟨hineq1, hineq2⟩,
                                                              by rw [hceffv, hmx3v, hmx1v, hmx2v],
                                                              hbits_le, hbits_lt, hbarrier⟩
                                                          · simp [hpass] at hacc

private lemma five_prime_arch_transfer_bound
    (S : RealLogSpec)
    (a2_cap a3_cap a5_cap a7_cap e_cap min_m : ℕ)
    (hmin_ge2 : 2 ≤ min_m)
    (hineq1 : 65 * a2_cap + 102 * a3_cap + 221 * (if 64 ≤ min_m then 1 else 16) ≤ 221 * e_cap)
    (hineq2 : 720 * a5_cap + 871 * a7_cap + 1072 * (if 64 ≤ min_m then 1 else 16) ≤ 1072 * e_cap)
    (a b c d e M : ℕ)
    (hM_ge : min_m ≤ M)
    (ha' : (a : ℝ) ≤ (a2_cap : ℝ) * (S.L M) ^ 4)
    (hb' : (b : ℝ) ≤ (a3_cap : ℝ) * (S.L M) ^ 4)
    (hc' : (c : ℝ) ≤ (a5_cap : ℝ) * (S.L M) ^ 4)
    (hd' : (d : ℝ) ≤ (a7_cap : ℝ) * (S.L M) ^ 4)
    (harch : 11 ^ e ≤ 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d) :
    (e : ℝ) ≤ (e_cap : ℝ) * (S.L M) ^ 4 := by
  obtain ⟨hr2, hr3, hr5, hr7⟩ := exact_log_ratios_rust S
  have hL2_gt : (2 : ℝ) / 3 < S.L 2 := S.log_two_bounds.1
  have hL2_pos : 0 < S.L 2 := by linarith
  have hfour_lt_L64 : (4 : ℝ) < S.L 64 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, S.map_pow (by norm_num) 6]
    push_cast
    linarith
  have hL2_lt_L11 : S.L 2 < S.L 11 := S.strictMonoOn_pos (by norm_num) (by norm_num)
  have hL11_pos : 0 < S.L 11 := lt_trans hL2_pos hL2_lt_L11
  have hM_ge2 : 2 ≤ M := le_trans hmin_ge2 hM_ge
  have hLM_ge : S.L 2 ≤ S.L M := by
    rcases eq_or_lt_of_le hM_ge2 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (S.strictMonoOn_pos (by norm_num) (by exact_mod_cast hlt))
  have hLM_pos : 0 < S.L M := lt_of_lt_of_le hL2_pos hLM_ge
  have hLM4_nn : 0 ≤ (S.L M) ^ 4 := by positivity
  have hmargin : S.L 2 ≤ ((if 64 ≤ min_m then 1 else 16 : ℕ) : ℝ) * S.L 11 * (S.L M) ^ 4 := by
    by_cases h64 : 64 ≤ min_m
    · simp only [h64, ↓reduceIte, Nat.cast_one, one_mul]
      have hLM64 : (4 : ℝ) < S.L M := by
        have h2 : S.L 64 ≤ S.L M := by
          have h64M : 64 ≤ M := le_trans h64 hM_ge
          rcases eq_or_lt_of_le h64M with rfl | hlt
          · norm_num
          · exact le_of_lt (S.strictMonoOn_pos (by norm_num) (by exact_mod_cast hlt))
        linarith
      have hpow : (1 : ℝ) ≤ (S.L M) ^ 4 := by
        have hsq : (1 : ℝ) ≤ (S.L M) ^ 2 := by nlinarith
        nlinarith
      calc S.L 2 ≤ S.L 11 := le_of_lt hL2_lt_L11
        _ = S.L 11 * 1 := (mul_one _).symm
        _ ≤ S.L 11 * (S.L M) ^ 4 := mul_le_mul_of_nonneg_left hpow (le_of_lt hL11_pos)
    · simp only [h64, ↓reduceIte, Nat.cast_ofNat]
      have h1 : (2 : ℝ) / 3 < S.L M := lt_of_lt_of_le hL2_gt hLM_ge
      have h2 : (4 : ℝ) / 9 < (S.L M) ^ 2 := by nlinarith
      have hpow : (16 : ℝ) / 81 < (S.L M) ^ 4 := by nlinarith
      have h16 : (1 : ℝ) ≤ 16 * (S.L M) ^ 4 := by linarith
      calc S.L 2 ≤ S.L 11 := le_of_lt hL2_lt_L11
        _ = S.L 11 * 1 := (mul_one _).symm
        _ ≤ S.L 11 * (16 * (S.L M) ^ 4) := mul_le_mul_of_nonneg_left h16 (le_of_lt hL11_pos)
        _ = 16 * S.L 11 * (S.L M) ^ 4 := by ring
  have harch_R : ((11 : ℝ) ^ e) ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b + (5 : ℝ) ^ c * (7 : ℝ) ^ d := by
    exact_mod_cast harch
  have hmax_case : (11 : ℝ) ^ e ≤ 2 * (2 : ℝ) ^ a * (3 : ℝ) ^ b ∨
      (11 : ℝ) ^ e ≤ 2 * (5 : ℝ) ^ c * (7 : ℝ) ^ d := by
    rcases le_total ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ((5 : ℝ) ^ c * (7 : ℝ) ^ d) with hle | hle
    · right; linarith
    · left; linarith
  rcases hmax_case with h23 | h57
  · have hlog : S.L ((11 : ℝ) ^ e) ≤ S.L (2 * (2 : ℝ) ^ a * (3 : ℝ) ^ b) := by
      rcases eq_or_lt_of_le h23 with heq | hlt
      · rw [heq]
      · exact le_of_lt (S.strictMonoOn_pos (by positivity) hlt)
    rw [S.map_pow (by norm_num) e, S.map_mul (by positivity) (by positivity),
      S.map_mul (by norm_num) (by positivity),
      S.map_pow (by norm_num) a, S.map_pow (by norm_num) b] at hlog
    have hL3_pos : 0 < S.L 3 := lt_trans hL2_pos (S.strictMonoOn_pos (by norm_num) (by norm_num))
    have h1R : (65 : ℝ) * (a2_cap : ℝ) + 102 * (a3_cap : ℝ) +
        221 * ((if 64 ≤ min_m then 1 else 16 : ℕ) : ℝ) ≤ 221 * (e_cap : ℝ) := by
      exact_mod_cast hineq1
    have hterm_a : 221 * ((a : ℝ) * S.L 2) ≤ (65 * (a2_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      have ha1 : (a : ℝ) * (221 * S.L 2) ≤ ((a2_cap : ℝ) * (S.L M) ^ 4) * (221 * S.L 2) :=
        mul_le_mul_of_nonneg_right ha' (by linarith)
      have ha2 : ((a2_cap : ℝ) * (S.L M) ^ 4) * (221 * S.L 2) ≤
          ((a2_cap : ℝ) * (S.L M) ^ 4) * (65 * S.L 11) :=
        mul_le_mul_of_nonneg_left (le_of_lt hr2) (mul_nonneg (Nat.cast_nonneg _) hLM4_nn)
      linarith
    have hterm_b : 221 * ((b : ℝ) * S.L 3) ≤ (102 * (a3_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      have hb1 : (b : ℝ) * (221 * S.L 3) ≤ ((a3_cap : ℝ) * (S.L M) ^ 4) * (221 * S.L 3) :=
        mul_le_mul_of_nonneg_right hb' (by linarith)
      have hb2 : ((a3_cap : ℝ) * (S.L M) ^ 4) * (221 * S.L 3) ≤
          ((a3_cap : ℝ) * (S.L M) ^ 4) * (102 * S.L 11) :=
        mul_le_mul_of_nonneg_left (le_of_lt hr3) (mul_nonneg (Nat.cast_nonneg _) hLM4_nn)
      linarith
    have hsum_le : 221 * ((e : ℝ) * S.L 11) ≤
        ((65 : ℝ) * (a2_cap : ℝ) + 102 * (a3_cap : ℝ) +
          221 * ((if 64 ≤ min_m then 1 else 16 : ℕ) : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      linarith
    have h221 : 221 * ((e : ℝ) * S.L 11) ≤ (221 * (e_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) :=
      hsum_le.trans (mul_le_mul_of_nonneg_right h1R (mul_nonneg hLM4_nn (le_of_lt hL11_pos)))
    have hpos : 0 < 221 * S.L 11 := by positivity
    nlinarith
  · have hlog : S.L ((11 : ℝ) ^ e) ≤ S.L (2 * (5 : ℝ) ^ c * (7 : ℝ) ^ d) := by
      rcases eq_or_lt_of_le h57 with heq | hlt
      · rw [heq]
      · exact le_of_lt (S.strictMonoOn_pos (by positivity) hlt)
    rw [S.map_pow (by norm_num) e, S.map_mul (by positivity) (by positivity),
      S.map_mul (by norm_num) (by positivity),
      S.map_pow (by norm_num) c, S.map_pow (by norm_num) d] at hlog
    have hL5_pos : 0 < S.L 5 := lt_trans hL2_pos (S.strictMonoOn_pos (by norm_num) (by norm_num))
    have hL7_pos : 0 < S.L 7 := lt_trans hL5_pos (S.strictMonoOn_pos (by norm_num) (by norm_num))
    have h2R : (720 : ℝ) * (a5_cap : ℝ) + 871 * (a7_cap : ℝ) +
        1072 * ((if 64 ≤ min_m then 1 else 16 : ℕ) : ℝ) ≤ 1072 * (e_cap : ℝ) := by
      exact_mod_cast hineq2
    have hterm_c : 1072 * ((c : ℝ) * S.L 5) ≤ (720 * (a5_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      have hc1 : (c : ℝ) * (1072 * S.L 5) ≤ ((a5_cap : ℝ) * (S.L M) ^ 4) * (1072 * S.L 5) :=
        mul_le_mul_of_nonneg_right hc' (by linarith)
      have hc2 : ((a5_cap : ℝ) * (S.L M) ^ 4) * (1072 * S.L 5) ≤
          ((a5_cap : ℝ) * (S.L M) ^ 4) * (720 * S.L 11) :=
        mul_le_mul_of_nonneg_left (le_of_lt hr5) (mul_nonneg (Nat.cast_nonneg _) hLM4_nn)
      linarith
    have hterm_d : 1072 * ((d : ℝ) * S.L 7) ≤ (871 * (a7_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      have hd1 : (d : ℝ) * (1072 * S.L 7) ≤ ((a7_cap : ℝ) * (S.L M) ^ 4) * (1072 * S.L 7) :=
        mul_le_mul_of_nonneg_right hd' (by linarith)
      have hd2 : ((a7_cap : ℝ) * (S.L M) ^ 4) * (1072 * S.L 7) ≤
          ((a7_cap : ℝ) * (S.L M) ^ 4) * (871 * S.L 11) :=
        mul_le_mul_of_nonneg_left (le_of_lt hr7) (mul_nonneg (Nat.cast_nonneg _) hLM4_nn)
      linarith
    have hsum_le : 1072 * ((e : ℝ) * S.L 11) ≤
        ((720 : ℝ) * (a5_cap : ℝ) + 871 * (a7_cap : ℝ) +
          1072 * ((if 64 ≤ min_m then 1 else 16 : ℕ) : ℝ)) * ((S.L M) ^ 4 * S.L 11) := by
      linarith
    have h1072 : 1072 * ((e : ℝ) * S.L 11) ≤ (1072 * (e_cap : ℝ)) * ((S.L M) ^ 4 * S.L 11) :=
      hsum_le.trans (mul_le_mul_of_nonneg_right h2R (mul_nonneg hLM4_nn (le_of_lt hL11_pos)))
    have hpos : 0 < 1072 * S.L 11 := by positivity
    nlinarith

/-- **End-to-End Aeneas Soundness of Extracted Rust `verify_five_prime_r4_closure_budget`:**
For EVERY budget witness `w` accepted by the extracted Rust kernel (`CertVerdict.Accept verified`),
EVERY `Complex`-free `RealLogSpec S`, and EVERY tuple `(a, b, c, d, e)` with `M = max(a,b,c,d,e)`
satisfying the four `r = 4` `p`-adic valuation bounds in `w` and the archimedean inequality
`11^e ≤ 2^a 3^b + 5^c 7^d`:
1. The accepted payload echoes the exact checked fields of `w` (`a2_cap`, `a3_cap`, `a5_cap`,
   `a7_cap`, `e_cap`, `min_m`, and `ceiling_t`);
2. Whenever `u384Val verified.min_m ≤ M`, the archimedean transfer bound
   `(e : ℝ) ≤ verified.e_cap * (S.L M)^4` holds;
3. Unconditionally (whether `M ≥ min_m` or `M < min_m ≤ ceiling_t`),
   `M < u384Val verified.ceiling_t`! -/
theorem rust_verify_five_prime_r4_closure_budget_sound
    (S : RealLogSpec)
    (w : diophantine_reduce.FivePrimeR4BudgetWitness)
    (verified : diophantine_reduce.VerifiedFivePrimeR4Closure)
    (hacc : diophantine_reduce.verify_five_prime_r4_closure_budget w =
      ok (CertVerdict.Accept verified))
    (a b c d e M : ℕ)
    (hM_eq : M = max (max (max a b) (max c d)) e)
    (ha : u384Val w.min_m ≤ M → (a : ℝ) ≤ (w.a2_cap.val : ℝ) * (S.L M) ^ 4)
    (hb : u384Val w.min_m ≤ M → (b : ℝ) ≤ (w.a3_cap.val : ℝ) * (S.L M) ^ 4)
    (hc : u384Val w.min_m ≤ M → (c : ℝ) ≤ (w.a5_cap.val : ℝ) * (S.L M) ^ 4)
    (hd : u384Val w.min_m ≤ M → (d : ℝ) ≤ (w.a7_cap.val : ℝ) * (S.L M) ^ 4)
    (harch : 11 ^ e ≤ 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d) :
    verified.a2_cap = w.a2_cap ∧
    verified.a3_cap = w.a3_cap ∧
    verified.a5_cap = w.a5_cap ∧
    verified.a7_cap = w.a7_cap ∧
    verified.e_cap = w.e_cap ∧
    verified.min_m = w.min_m ∧
    verified.ceiling_t = w.ceiling_t ∧
    (u384Val verified.min_m ≤ M → (e : ℝ) ≤ (verified.e_cap.val : ℝ) * (S.L M) ^ 4) ∧
    M < u384Val verified.ceiling_t := by
  obtain ⟨hva2, hva3, hva5, hva7, hve, hvmin, hvceil,
      hmin_ge2, hceil_ge64, hmin_le_ceil, ⟨hineq1, hineq2⟩, hceff_eq, _, hbits_lt, hbar_nat⟩ :=
    rust_verify_five_prime_r4_closure_budget_arith w verified hacc
  have hL2_gt : (2 : ℝ) / 3 < S.L 2 := S.log_two_bounds.1
  have hfour_lt_L64 : (4 : ℝ) < S.L 64 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, S.map_pow (by norm_num) 6]
    push_cast
    linarith
  have he_bound : u384Val w.min_m ≤ M → (e : ℝ) ≤ (w.e_cap.val : ℝ) * (S.L M) ^ 4 := fun hM_ge =>
    five_prime_arch_transfer_bound S w.a2_cap.val w.a3_cap.val w.a5_cap.val w.a7_cap.val w.e_cap.val
      (u384Val w.min_m) hmin_ge2 hineq1 hineq2 a b c d e M hM_ge
      (ha hM_ge) (hb hM_ge) (hc hM_ge) (hd hM_ge) harch
  refine ⟨hva2, hva3, hva5, hva7, hve, hvmin, hvceil, (by simpa [hvmin, hve] using he_bound), ?_⟩
  rw [hvceil]
  by_contra hM_ge_T
  push Not at hM_ge_T
  have hM_ge_min : u384Val w.min_m ≤ M := le_trans hmin_le_ceil hM_ge_T
  have hM_le_ceff : (M : ℝ) ≤ (verified.c_eff.val : ℝ) * (S.L M) ^ 4 := by
    have hLM4_nn : (0 : ℝ) ≤ (S.L M) ^ 4 := by positivity
    have ha_le : (w.a2_cap.val : ℝ) ≤ (verified.c_eff.val : ℝ) :=
      Nat.cast_le.mpr (by rw [hceff_eq]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    have hb_le : (w.a3_cap.val : ℝ) ≤ (verified.c_eff.val : ℝ) :=
      Nat.cast_le.mpr (by rw [hceff_eq]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    have hc_le : (w.a5_cap.val : ℝ) ≤ (verified.c_eff.val : ℝ) :=
      Nat.cast_le.mpr (by rw [hceff_eq]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have hd_le : (w.a7_cap.val : ℝ) ≤ (verified.c_eff.val : ℝ) :=
      Nat.cast_le.mpr (by rw [hceff_eq]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    have he_le : (w.e_cap.val : ℝ) ≤ (verified.c_eff.val : ℝ) :=
      Nat.cast_le.mpr (by rw [hceff_eq]; exact le_max_right _ _)
    have h1 := (ha hM_ge_min).trans (mul_le_mul_of_nonneg_right ha_le hLM4_nn)
    have h2 := (hb hM_ge_min).trans (mul_le_mul_of_nonneg_right hb_le hLM4_nn)
    have h3 := (hc hM_ge_min).trans (mul_le_mul_of_nonneg_right hc_le hLM4_nn)
    have h4 := (hd hM_ge_min).trans (mul_le_mul_of_nonneg_right hd_le hLM4_nn)
    have h5 := (he_bound hM_ge_min).trans (mul_le_mul_of_nonneg_right he_le hLM4_nn)
    have hMR : (M : ℝ) = max (max (max (a : ℝ) (b : ℝ)) (max (c : ℝ) (d : ℝ))) (e : ℝ) := by
      rw [hM_eq]; push_cast; rfl
    conv_lhs => rw [hMR]
    exact max_le (max_le (max_le h1 h2) (max_le h3 h4)) h5
  have hT_pos : (0 : ℝ) < (u384Val w.ceiling_t : ℝ) := by exact_mod_cast (show 0 < u384Val w.ceiling_t by omega)
  have hLT_gt4 : (4 : ℝ) < S.L (u384Val w.ceiling_t) := by
    have h2 : S.L 64 ≤ S.L (u384Val w.ceiling_t) := by
      rcases eq_or_lt_of_le hceil_ge64 with heq | hlt
      · rw [← heq]; norm_num
      · exact le_of_lt (S.strictMonoOn_pos (by norm_num) (by exact_mod_cast hlt))
    linarith
  have hLT_lt : S.L (u384Val w.ceiling_t) < ((verified.ceiling_bits.val : ℝ) * 693148) / 1000000 := by
    have h1 : S.L (u384Val w.ceiling_t) < S.L ((2 : ℝ) ^ verified.ceiling_bits.val) :=
      S.strictMonoOn_pos hT_pos (by exact_mod_cast hbits_lt)
    rw [S.map_pow (by norm_num) verified.ceiling_bits.val] at h1
    have hbits_pos : (0 : ℝ) < (verified.ceiling_bits.val : ℝ) := by
      have : 0 < verified.ceiling_bits.val := by
        by_contra hz
        have hz0 : verified.ceiling_bits.val = 0 := by omega
        rw [hz0] at hbits_lt
        omega
      exact_mod_cast this
    have hL2 := realLogSpec_L2_lt_693148 S
    have hmul : (verified.ceiling_bits.val : ℝ) * S.L 2 <
        (verified.ceiling_bits.val : ℝ) * ((693148 : ℝ) / 1000000) :=
      mul_lt_mul_of_pos_left hL2 hbits_pos
    linarith
  have hT_bar : (verified.c_eff.val : ℝ) * (S.L (u384Val w.ceiling_t)) ^ 4 < (u384Val w.ceiling_t : ℝ) := by
    have hbar_R : (verified.c_eff.val : ℝ) * (((verified.ceiling_bits.val : ℝ) * 693148) ^ 4) <
        (u384Val w.ceiling_t : ℝ) * (1000000000000000000000000 : ℝ) := by
      exact_mod_cast hbar_nat
    have hpow_lt : (S.L (u384Val w.ceiling_t)) ^ 4 <
        (((verified.ceiling_bits.val : ℝ) * 693148) / 1000000) ^ 4 :=
      pow_lt_pow_left₀ hLT_lt (by linarith) (by decide)
    have hceff_nn : (0 : ℝ) ≤ (verified.c_eff.val : ℝ) := Nat.cast_nonneg _
    have h1 : (verified.c_eff.val : ℝ) * (S.L (u384Val w.ceiling_t)) ^ 4 ≤
        (verified.c_eff.val : ℝ) * (((verified.ceiling_bits.val : ℝ) * 693148) / 1000000) ^ 4 :=
      mul_le_mul_of_nonneg_left (le_of_lt hpow_lt) hceff_nn
    have h2 : (verified.c_eff.val : ℝ) * (((verified.ceiling_bits.val : ℝ) * 693148) / 1000000) ^ 4 <
        (u384Val w.ceiling_t : ℝ) := by
      have : (1000000 : ℝ) ^ 4 = (1000000000000000000000000 : ℝ) := by norm_num
      rw [div_pow, this]
      have hpos : (0 : ℝ) < (1000000000000000000000000 : ℝ) := by norm_num
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      exact hbar_R
    linarith
  have hLT4_pos : 0 < (S.L (u384Val w.ceiling_t)) ^ 4 := by positivity
  have hLM4_pos : 0 < (S.L M) ^ 4 := by
    have : S.L (u384Val w.ceiling_t) ≤ S.L M := by
      rcases eq_or_lt_of_le hM_ge_T with heq | hlt
      · rw [heq]
      · exact le_of_lt (S.strictMonoOn_pos hT_pos (by exact_mod_cast hlt))
    have : (4 : ℝ) < S.L M := by linarith
    positivity
  have hmono : (u384Val w.ceiling_t : ℝ) / (S.L (u384Val w.ceiling_t)) ^ 4 ≤ (M : ℝ) / (S.L M) ^ 4 := by
    rcases eq_or_lt_of_le hM_ge_T with heq | hlt
    · rw [heq]
    · exact le_of_lt (S.div_log_pow4_strictMono hT_pos hLT_gt4 (by exact_mod_cast hlt))
  have hT_gt : (verified.c_eff.val : ℝ) < (u384Val w.ceiling_t : ℝ) / (S.L (u384Val w.ceiling_t)) ^ 4 := by
    rw [lt_div_iff₀ hLT4_pos]; exact hT_bar
  have hM_le : (M : ℝ) / (S.L M) ^ 4 ≤ (verified.c_eff.val : ℝ) := by
    rw [div_le_iff₀ hLM4_pos]; exact hM_le_ceff
  linarith

end Max.Arithmetic.MaxArithClosureRefinement
