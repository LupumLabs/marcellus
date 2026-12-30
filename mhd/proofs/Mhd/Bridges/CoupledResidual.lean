import Mhd.Bridges.CoupledWords
import Mhd.Hall.DriftUpper

/-! The published NativeCt quantization error is exact, including subnormals. -/

namespace Mhd.CoupledRounding

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.CoupledPairing (quantize_bits residual_bits)
open Mhd.Generated.Dyadic (split_bits)
open Mhd.Generated.Checkpoint (finite)
open Mhd.HallCtExactBalanceScalar (binary64Value)
open Mhd.Checkpoint (units)

set_option autoImplicit false

/-- Shift the high bit to position 52, stopping at the least subnormal unit. -/
private theorem normalize {r : U64} (s : U32) (nz : r.val ≠ 0) (width : r.val < 2^53) :
    ∃ room k : U32,
      core.num.U64.leading_zeros r - 11#u32 = ok room ∧
      (if s < room then ok s else ok room) = ok k ∧ k.val ≤ s.val ∧ k.val ≤ 52 ∧
      r.val * 2^k.val < 2^53 ∧ (k.val < s.val → 2^52 ≤ r.val * 2^k.val) := by
  have log : Nat.log 2 r.val < 53 := (Nat.log_lt_iff_lt_pow (by decide) nz).mpr width
  have bits : r.bv ≠ 0 := fun h => nz (BitVec.toNat_eq.mp h)
  have zeros : (core.num.U64.leading_zeros r).val = 64 - Nat.log 2 r.val - 1 := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros r.bv)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.leadingZeros, if_neg bits, Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨room, sub, val, _⟩ := spec_imp_exists (U32.sub_spec
    (x := core.num.U64.leading_zeros r) (y := 11#u32)
    (by change 11 ≤ _; omega))
  have size : room.val = 52 - Nat.log 2 r.val := by
    rw [val, zeros]
    change 64 - Nat.log 2 r.val - 1 - 11 = _
    omega
  let k := if s < room then s else room
  have bound : k.val = min s.val room.val := by
    unfold k
    split
    · rename_i h
      exact (min_eq_left (le_of_lt (show s.val < room.val from h))).symm
    · rename_i h
      exact (min_eq_right (not_lt.mp (show ¬s.val < room.val from h))).symm
  refine ⟨room,k,sub,by unfold k; split <;> rfl,by omega,by omega,?_,?_⟩
  · calc
      _ < 2^(Nat.log 2 r.val).succ * 2^k.val :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro normal
    calc
      _ = 2^(Nat.log 2 r.val) * 2^k.val := by rw [← pow_add, show Nat.log 2 r.val + k.val = 52 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 nz)

/-- No rounding is needed anywhere in the residual's range. -/
theorem residual_spec (r : U64) (s : U32) (width : r.val < 2^53) (exponent : s.val ≤ 2045) :
    ∃ w : U64, residual_bits r s = ok w ∧ w.val < 2047 * 2^52 ∧
      units w.val = r.val * 2^s.val := by
  by_cases zero : r = 0#u64
  · subst r
    refine ⟨0#u64, by simp only [residual_bits, ↓reduceIte], by decide, ?_⟩
    rw [show (0#u64).val = 0 by rfl, zero_mul]
    rfl
  have nz : r.val ≠ 0 := by rw [UScalar.eq_equiv] at zero; exact zero
  obtain ⟨room,k,sub,pick,le,small,fits,hidden⟩ := normalize s nz width
  obtain ⟨e, se, ve, _⟩ := spec_imp_exists (U32.sub_spec (x := s) (y := k) le)
  have cast : (UScalar.cast .U64 e).val = e.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 e (by decide)
  have top : 1#u64 <<< 52#i32 = ok 4503599627370496#u64 := by rfl
  have bit : (4503599627370496#u64).val = 2^52 := rfl
  obtain ⟨a, ea, va⟩ := spec_imp_exists (U64.mul_spec
    (x := UScalar.cast .U64 e) (y := 4503599627370496#u64)
    (by rw [U64.max_eq, cast, bit]; omega))
  rw [cast, bit] at va
  obtain ⟨b, eb, vb, _⟩ := spec_imp_exists (U64.ShiftLeft_spec r k (by omega))
  have enough : r.val * 2^k.val < U64.size :=
    fits.trans (by rw [U64.size, U64.numBits]; decide)
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt enough] at vb
  obtain ⟨w, ew, vw⟩ := spec_imp_exists (U64.add_spec (x := a) (y := b)
    (by rw [U64.max_eq]; omega))
  refine ⟨w, ?_, by omega, ?_⟩
  · simp only [residual_bits, if_neg zero, lift, bind_tc_ok, sub, pick, se, top, ea, eb, ew]
  · rw [vw, va, Mhd.Drift.binade _ _ (by omega) (fun h => by rw [vb]; apply hidden; omega),
        vb, mul_assoc, ← pow_add, show k.val + e.val = s.val by omega]

theorem residual_value (r : U64) (s : U32) (width : r.val < 2^53) (exponent : s.val ≤ 2045) :
    ∃ w : U64, residual_bits r s = ok w ∧ w.val < 2047 * 2^52 ∧
      binary64Value w = (r.val : ℝ) * (2 : ℝ)^((s.val : ℤ) - 1074) := by
  obtain ⟨w,run,fin,u⟩ := residual_spec r s width exponent
  refine ⟨w,run,fin,?_⟩
  rw [Mhd.Drift.positive_units _ fin, u, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      sub_eq_add_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, mul_assoc]

def Reported (x u : ℝ) (out : Option (I16 × U64)) : Prop :=
  match out with
  | none => ¬Domain x u
  | some (q,w) =>
    Domain x u ∧ w.val < 2047 * 2^52 ∧ binary64Value w = |x - (q.val : ℝ) * u| ∧
    (binary64Value w = u / 2 → q.val % 2 = 0) ∧
    ∀ z : ℤ, binary64Value w ≤ |x - z * u|

/-- Source and unit words through both captured splits and the returned error word.
    The caller also requires finite floating reconstruction of the quantized value. -/
theorem reported_bits {x u : U64}
    (fx : finite x = ok true) (fu : finite u = ok true) (hu : 0 < binary64Value u) :
    ∃ out, (do
      let (m,s) ← split_bits x
      let (a,t) ← split_bits u
      quantize_bits m s a t) = ok out ∧ Reported (binary64Value x) (binary64Value u) out := by
  obtain ⟨out, run, spec⟩ := from_words fx fu hu
  obtain ⟨m, s, sx, _, _⟩ := Mhd.Checkpoint.split_spec x
  obtain ⟨a, t, su, _, _⟩ := Mhd.Checkpoint.split_spec u
  simp only [sx, su, bind_tc_ok] at run ⊢
  change Mhd.Generated.CoupledPairing.quantize m s a t = ok out at run
  change ∃ o, quantize_bits m s a t = ok o ∧ Reported _ _ o
  cases out with
  | none => exact ⟨none, by unfold quantize_bits; rw [run]; rfl, spec⟩
  | some row =>
    obtain ⟨q,r,b⟩ := row
    obtain ⟨inside,width,exponent,error,tie,near⟩ := spec
    obtain ⟨w,pack,fin,value⟩ := residual_value r b width exponent
    rw [← error] at value
    refine ⟨some (q,w), ?_, inside, fin, value, ?_, ?_⟩
    · unfold quantize_bits
      rw [run]
      change (do
        let i ← residual_bits r b
        ok (some (q,i))) = ok (some (q,w))
      rw [pack]
      rfl
    · rw [value]; exact tie
    · rw [value]; exact near

end Mhd.CoupledRounding
