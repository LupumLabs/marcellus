import Mhd.Generated.DyadicObstructionReplay
import Mathlib.Data.ZMod.Basic

/-! The extracted word operations return canonical representatives of the residue ring.
The signed input uses Rust's truncating remainder, including at the least signed word. -/

namespace Mhd.DyadicObstructionArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.DyadicObstruction.dyadic_obstruction_replay.kernel

set_option autoImplicit false

private theorem word_bound (w : U32) : w.val ≤ 4294967295 := by
  have h : w.val < 2 ^ 32 := w.hmax
  omega

private theorem wide_val (w : U32) : (UScalar.cast .U64 w).val = w.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 w (by decide)

private theorem wide_add (a b : U32) :
    ∃ s : U64, UScalar.cast .U64 a + UScalar.cast .U64 b = ok s ∧ s.val = a.val + b.val := by
  have ha := word_bound a
  have hb := word_bound b
  obtain ⟨s, hr, hv⟩ := spec_imp_exists (U64.add_spec
    (x := UScalar.cast .U64 a) (y := UScalar.cast .U64 b)
    (by rw [wide_val, wide_val, U64.max_eq]; omega))
  exact ⟨s, hr, by simpa only [wide_val] using hv⟩

private theorem reduce_wide (w : U64) (m : U32) (hm : 0 < m.val) :
    ∃ r : U64, w % UScalar.cast .U64 m = ok r ∧
      (UScalar.cast .U32 r).val < m.val ∧
      ((UScalar.cast .U32 r).val : ZMod m.val) = (w.val : ZMod m.val) := by
  obtain ⟨r, run, value⟩ := spec_imp_exists
    (U64.rem_spec w (y := UScalar.cast .U64 m) (by rw [wide_val]; omega))
  have rv : r.val = w.val % m.val := by simpa only [wide_val] using value
  have small : r.val < m.val := rv ▸ Nat.mod_lt _ hm
  have fit : r.val ≤ UScalar.max .U32 := by
    have bound := word_bound m
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    omega
  have narrow : (UScalar.cast .U32 r).val = r.val := by
    simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .U32 r fit
  exact ⟨r, run, narrow ▸ small, by rw [narrow, rv, ZMod.natCast_mod]⟩

/-- Two canonical words compare equal exactly when their ring elements do. -/
theorem word_eq_iff {a b m : U32} (ha : a.val < m.val) (hb : b.val < m.val) :
    a = b ↔ (a.val : ZMod m.val) = (b.val : ZMod m.val) := by
  refine ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq ?_⟩
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

theorem word_zero_iff {a m : U32} (ha : a.val < m.val) :
    a.val = 0 ↔ (a.val : ZMod m.val) = 0 := by
  constructor
  · intro h
    rw [h, Nat.cast_zero]
  · intro h
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_zero] using congrArg ZMod.val h

theorem add_mod_spec (a b m : U32) (hm : 0 < m.val) :
    ∃ w : U32, add_mod a b m = ok w ∧ w.val < m.val ∧
      (w.val : ZMod m.val) = (a.val : ZMod m.val) + b.val := by
  obtain ⟨s, add, sum⟩ := wide_add a b
  obtain ⟨r, rem, small, cast⟩ := reduce_wide s m hm
  refine ⟨_, ?_, small, ?_⟩
  · simp only [add_mod, lift, bind_tc_ok, add, rem]
  · rwa [sum, Nat.cast_add] at cast

theorem sub_mod_spec (a b m : U32) (hm : 0 < m.val) (hb : b.val < m.val) :
    ∃ w : U32, sub_mod a b m = ok w ∧ w.val < m.val ∧
      (w.val : ZMod m.val) = (a.val : ZMod m.val) - b.val := by
  obtain ⟨s, add, sum⟩ := wide_add a m
  have le : b.val ≤ a.val + m.val := by omega
  obtain ⟨d, sub, diff⟩ := spec_imp_exists
    (U64.sub_spec (x := s) (y := UScalar.cast .U64 b) (by simpa only [wide_val, sum] using le))
  have dv : d.val = a.val + m.val - b.val := by simpa only [sum, wide_val] using diff.1
  obtain ⟨r, rem, small, cast⟩ := reduce_wide d m hm
  refine ⟨_, ?_, small, ?_⟩
  · simp only [sub_mod, lift, bind_tc_ok, add, sub, rem]
  · simpa only [dv, Nat.cast_sub le, Nat.cast_add, ZMod.natCast_self, add_zero] using cast

theorem mul_mod_spec (a b m : U32) (hm : 0 < m.val) :
    ∃ w : U32, mul_mod a b m = ok w ∧ w.val < m.val ∧
      (w.val : ZMod m.val) = (a.val : ZMod m.val) * b.val := by
  have fit := Nat.mul_le_mul (word_bound a) (word_bound b)
  obtain ⟨p, mul, product⟩ := spec_imp_exists (U64.mul_spec
    (x := UScalar.cast .U64 a) (y := UScalar.cast .U64 b)
    (by rw [wide_val, wide_val, U64.max_eq]; omega))
  obtain ⟨r, rem, small, cast⟩ := reduce_wide p m hm
  refine ⟨_, ?_, small, ?_⟩
  · simp only [mul_mod, lift, bind_tc_ok, mul, rem]
  · simpa only [product, wide_val, Nat.cast_mul] using cast

private theorem narrow_signed (x : I64) (m : U32) (lo : 0 ≤ x.val) (hi : x.val < m.val) :
    (IScalar.hcast .U32 x).val < m.val ∧
      ((IScalar.hcast .U32 x).val : ZMod m.val) = (x.val : ZMod m.val) := by
  have fit : x.val ≤ UScalar.max .U32 := by
    have bound := word_bound m
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    omega
  have val : ((IScalar.hcast .U32 x).val : ℤ) = x.val := by
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U32 x ⟨lo, fit⟩
  refine ⟨by omega, ?_⟩
  simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod m.val)) val

theorem reduce_signed_spec (x : I64) (m : U32) (hm : 0 < m.val) :
    ∃ w : U32, reduce_signed x m = ok w ∧ w.val < m.val ∧
      (w.val : ZMod m.val) = (x.val : ZMod m.val) := by
  have bound := word_bound m
  have fit : (m.val : ℤ) ≤ IScalar.max .I64 := by
    rw [IScalar.max_IScalarTy_I64_eq, I64.max_eq]
    omega
  have mw : (UScalar.hcast .I64 m).val = (m.val : ℤ) := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 m fit
  have pos : 0 < (m.val : ℤ) := by exact_mod_cast hm
  obtain ⟨r, rem, value⟩ := spec_imp_exists
    (I64.rem_spec x (y := UScalar.hcast .I64 m) (by rw [mw]; omega))
  have rv : r.val = x.val.tmod m.val := by simpa only [mw] using value
  have lo : -(m.val : ℤ) < r.val := rv ▸ Int.lt_tmod_of_pos _ pos
  have hi : r.val < (m.val : ℤ) := rv ▸ Int.tmod_lt_of_pos _ pos
  have cast : (r.val : ZMod m.val) = (x.val : ZMod m.val) := by
    rw [rv, Int.tmod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero]
  by_cases h : r < 0#i64
  · have neg : r.val < 0 := h
    obtain ⟨s, add, sum⟩ := spec_imp_exists (I64.add_spec (x := r) (y := UScalar.hcast .I64 m)
      (by rw [mw, I64.min_eq]; omega) (by rw [mw, I64.max_eq]; omega))
    have sv : s.val = r.val + m.val := by simpa only [mw] using sum
    obtain ⟨small, narrow⟩ := narrow_signed s m (by omega) (by omega)
    refine ⟨_, ?_, small, ?_⟩
    · simp only [reduce_signed, lift, bind_tc_ok, rem, h, if_true, add]
    · simpa only [sv, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, cast] using narrow
  · have nonneg : 0 ≤ r.val := by
      change ¬ r.val < 0 at h
      omega
    obtain ⟨small, narrow⟩ := narrow_signed r m nonneg hi
    exact ⟨_, by simp only [reduce_signed, lift, bind_tc_ok, rem, h, if_false], small,
      narrow.trans cast⟩

theorem weighted_current_spec (r : U64) (y m : U32) (hm : 0 < m.val) :
    ∃ w : U32, weighted_current r y m = ok w ∧ w.val < m.val ∧
      (w.val : ZMod m.val) = (r.val : ZMod m.val) * y.val := by
  by_cases h : y = 0#u32
  · subst y
    refine ⟨0#u32, by simp [weighted_current], hm, ?_⟩
    simp only [show (0#u32 : U32).val = 0 by rfl, Nat.cast_zero, mul_zero]
  · obtain ⟨v, rem, _, value⟩ := reduce_wide r m hm
    obtain ⟨w, mul, small, cast⟩ := mul_mod_spec (UScalar.cast .U32 v) y m hm
    refine ⟨w, ?_, small, ?_⟩
    · simp only [weighted_current, h, if_false, lift, bind_tc_ok, rem, mul]
    · rwa [value] at cast

/-- info: 'Mhd.DyadicObstructionArithmetic.add_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_mod_spec

/-- info: 'Mhd.DyadicObstructionArithmetic.sub_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sub_mod_spec

/-- info: 'Mhd.DyadicObstructionArithmetic.mul_mod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_mod_spec

/-- info: 'Mhd.DyadicObstructionArithmetic.reduce_signed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduce_signed_spec

/-- info: 'Mhd.DyadicObstructionArithmetic.weighted_current_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_current_spec

end Mhd.DyadicObstructionArithmetic
