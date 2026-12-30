import Mhd.Restart.Carry
import Mhd.Restart.Dyadic
import Mathlib.Algebra.BigOperators.Fin

/-! Signed updates and exact accumulation of finite words in any order. -/

namespace Mhd.WordSum

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.WordSum
open Mhd.Generated.Dyadic (split_bits)
open Mhd.Generated.Checkpoint (finite)
open Mhd.Checkpoint (signedUnits)
open Finset

set_option autoImplicit false

private theorem offset (s : U32) (small : s.val ≤ 2045) :
    ∃ i j : U32, s / 64#u32 = ok i ∧ s % 64#u32 = ok j ∧
      (UScalar.cast .Usize i).val = s.val / 64 ∧ j.val = s.val % 64 ∧
      (UScalar.cast .Usize i).val < 32 := by
  obtain ⟨i, div, vi⟩ := spec_imp_exists (U32.div_spec s (y := 64#u32) (by decide))
  obtain ⟨j, rem, vj⟩ := spec_imp_exists (U32.rem_spec s (y := 64#u32) (by decide))
  have cast : (UScalar.cast .Usize i).val = i.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    rw [UScalarTy.Usize_numBits_eq]
    rw [UScalarTy.U32_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> omega
  have val : i.val = s.val / 64 := vi
  exact ⟨i,j,div,rem,cast.trans val,vj,by omega⟩

private theorem align (a : I64) (r : U32) (lo : 0 ≤ a.val) (hi : a.val < 2^53)
    (hr : r.val < 64) :
    ∃ p : U128, IScalar.hcast .U128 a <<< r = ok p ∧ p.val < 2^116 ∧ (p.val : ℤ) = a.val * 2^r.val := by
  let x := IScalar.hcast .U128 a
  have hx : (x.val : ℤ) = a.val := by
    unfold x
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt lo, Int.toNat_of_nonneg lo]
    change a.val < 2^128
    omega
  obtain ⟨p, shift, val, _⟩ := spec_imp_exists (U128.ShiftLeft_spec x r (by omega))
  have limit : x.val * 2^r.val < 2^116 := by
    calc
      _ < 2^53 * (2:ℕ)^r.val := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ 2^53 * (2:ℕ)^63 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [← pow_add]
  have fits : x.val * 2^r.val < U128.size :=
    lt_trans limit (by rw [U128.size, U128.numBits]; decide)
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits] at val
  refine ⟨p, shift, val.symm ▸ limit, ?_⟩
  rw [val, Int.natCast_mul, hx, Int.natCast_pow, show (↑(2:ℕ) : ℤ) = 2 from rfl]

private theorem update (words : Words) (i j s : U32) (a : I64) (neg : Bool)
    (lo : 0 ≤ a.val) (hi : a.val < 2^53)
    (vi : (UScalar.cast .Usize i).val = s.val / 64) (vj : j.val = s.val % 64)
    (bound : (UScalar.cast .Usize i).val < 32) :
    ∃ out, (do
      let p ← IScalar.hcast .U128 a <<< j
      deposit words (UScalar.cast .Usize i) p neg) = ok out ∧
      value out = (value words + polarity neg * a.val * 2^s.val).bmod (2^(36*64)) := by
  obtain ⟨p,shift,limit,vp⟩ := align a j lo hi (by omega)
  obtain ⟨out,run,eq⟩ := deposit_spec words _ p neg bound limit
  refine ⟨out, by rw [shift]; exact run, ?_⟩
  rw [eq, value, Int.bmod_add_bmod, vi, vp, ← mul_assoc (polarity neg),
      vj, mul_left_comm, base, ← pow_mul, ← pow_add]
  rw [Nat.add_comm, Nat.mod_add_div]

/-- The 53-bit significand can touch two limbs before carry propagation. -/
theorem add_spec (words : Words) (m : I64) (s : U32)
    (small : |m.val| < 2^53) (range : s.val ≤ 2045) :
    ∃ out, add words m s = ok out ∧
      value out = (value words + m.val * 2^s.val).bmod (2^(36*64)) := by
  by_cases hz : m = 0#i64
  · subst m
    refine ⟨words, by simp only [add, ↓reduceIte], ?_⟩
    simp only [show (0#i64).val = 0 from rfl, zero_mul, add_zero, value, Int.bmod_bmod]
  obtain ⟨i,j,div,rem,vi,vj,bound⟩ := offset s range
  have bounds := abs_lt.mp small
  by_cases neg : m.val < 0
  · obtain ⟨a, ea, va⟩ := spec_imp_exists (HNeg.hNeg.step m (by
      intro h
      rw [h, IScalar.min_IScalarTy_I64_eq, I64.min_eq] at bounds
      omega))
    obtain ⟨out,run,eq⟩ := update words i j s a true (by omega) (by omega) vi vj bound
    refine ⟨out, ?_, ?_⟩
    · simpa only [add, if_neg hz, div, rem, lift, bind_tc_ok, if_pos (show m < 0#i64 from neg), ea]
        using run
    · simpa only [polarity, ↓reduceIte, va, neg_one_mul, neg_neg] using eq
  obtain ⟨out,run,eq⟩ := update words i j s m false (by omega) (by omega) vi vj bound
  refine ⟨out, ?_, ?_⟩
  · simpa only [add, if_neg hz, div, rem, lift, bind_tc_ok, if_neg (show ¬m < 0#i64 from neg)]
      using run
  · simpa only [polarity, Bool.false_eq_true, ↓reduceIte, one_mul] using eq

private theorem no_wrap {v : ℤ} {k : ℕ} (fits : v.natAbs < 2^k) :
    v.bmod (2^(k+1)) = v := by
  apply Int.bmod_eq_of_le_mul_two <;> rw [pow_succ] <;> omega

/-- Execute the extracted split and signed update in traversal order. -/
def accumulate : (n : ℕ) → (Fin n → U64) → Result Words
  | 0, _ => ok (Array.repeat 36#usize 0#u64)
  | n+1, f => do
    let a ← accumulate n (fun i => f i.castSucc)
    let (m,s) ← split_bits (f (Fin.last n))
    add a m s

theorem zero : value (Array.repeat 36#usize 0#u64) = 0 := by
  have all (i : ℕ) : limb (Array.repeat 36#usize 0#u64) i = 0#u64 :=
    List.getElem?_getD_replicate_default_eq 0#u64 36 i
  simp only [value, packed, all, show (0#u64).val = 0 from rfl, Nat.cast_zero, mul_zero,
    sum_const_zero]
  exact Int.zero_bmod

/-- Each prefix fits. No ordering assumption on the signed inputs is needed. -/
theorem exact_sum (n : ℕ) (f : Fin n → U64)
    (hn : n ≤ 2^64) (finite : ∀ i, finite (f i) = ok true) :
    ∃ out, accumulate n f = ok out ∧ value out = ∑ i, signedUnits (f i) := by
  induction n with
  | zero => exact ⟨_,rfl,by simpa using zero⟩
  | succ n ih =>
    obtain ⟨a,ea,va⟩ := ih (fun i => f i.castSucc) (by omega) (fun i => finite i.castSucc)
    obtain ⟨m,s,split,_,_⟩ := Mhd.Checkpoint.split_spec (f (Fin.last n))
    obtain ⟨small,range,_⟩ := Mhd.Checkpoint.split_bounds (finite _) split
    obtain ⟨out,run,eq⟩ := add_spec a m s small range
    refine ⟨out,?_,?_⟩
    · simp only [accumulate, ea, split, bind_tc_ok]
      exact run
    · have fits := no_wrap (Mhd.Checkpoint.sum_fits f hn finite univ)
      rw [show 36*64-1+1 = (36*64 : ℕ) from rfl] at fits
      rw [eq, va, (Mhd.Checkpoint.split_value split).1, ← fits, Fin.sum_univ_castSucc]

open Mhd.HallCtExactBalanceScalar (binary64Value)

theorem real_sum {n : ℕ} {f : Fin n → U64} {out : Words}
    (hn : n ≤ 2^64) (hf : ∀ i, finite (f i) = ok true) (run : accumulate n f = ok out) :
    (value out : ℝ) * (2 : ℝ)^(-1074 : ℤ) = ∑ i, binary64Value (f i) := by
  obtain ⟨b,steps,eq⟩ := exact_sum n f hn hf
  rw [run] at steps
  cases steps
  simp only [eq, Int.cast_sum, sum_mul, Mhd.Checkpoint.value_in_units]

/-- Check the original pressure words without changing their gauge. -/
theorem pressure {n : ℕ} (pos : 0 < n) (hn : n ≤ 2^64) (f : Fin n → U64)
    (hf : ∀ i, finite (f i) = ok true) (limit : U64)
    (hl : Mhd.Generated.Checkpoint.within 0#u64 limit = ok true) :
    ∃ out, accumulate n f = ok out ∧
      ((value out).natAbs ≤ (signedUnits limit).natAbs * n ↔
        |(∑ i, binary64Value (f i)) / (n : ℝ)| ≤ binary64Value limit) := by
  obtain ⟨out,run,eq⟩ := exact_sum n f hn hf
  exact ⟨out,run,by rw [eq, Mhd.Checkpoint.pressure_iff pos f limit hl]⟩

end Mhd.WordSum
