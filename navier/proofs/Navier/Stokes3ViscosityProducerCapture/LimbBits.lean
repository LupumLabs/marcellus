import Navier.Stokes3ViscosityProducerCapture.LimbOrder

/-! The emitted bit count supplies a strict magnitude bound. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem leading_count (word : U64) (nonzero : word ≠ 0#u64) :
    (core.num.U64.leading_zeros word).val = 64 - Nat.log 2 word.val - 1 := by
  have bvNonzero : word.bv ≠ (0 : BitVec 64) := by
    intro zero
    apply nonzero
    exact congrArg (fun bv => (⟨bv⟩ : U64)) zero
  unfold core.num.U64.leading_zeros BitVec.leadingZeros
  change (if word.bv = 0 then 64 else 64 - Nat.log 2 word.val - 1) % 2 ^ 32 = _
  rw [if_neg bvNonzero]
  apply Nat.mod_eq_of_lt
  omega

/-- A successful bit count is bounded by capacity and strictly bounds the stored magnitude. -/
theorem bits_bounds_spec (a : Words) :
    bits a ⦃ out => out.val ≤ 10240 ∧ wordsValue a < 2 ^ out.val ∧
      (wordsValue a ≠ 0 → 0 < out.val ∧ 2 ^ (out.val - 1) ≤ wordsValue a) ⦄ := by
  obtain ⟨n, nCall, nMeaning⟩ := spec_imp_exists (length_spec a)
  unfold bits
  rw [nCall, bind_tc_ok]
  by_cases empty : n.val = 0
  · have zero : n = 0#usize := UScalar.eq_of_val_eq empty
    have magnitude := (length_zero_iff nMeaning).mp zero
    simp only [empty, spec_ok]
    refine ⟨by decide, ?_, ?_⟩
    · change wordsValue a < 1
      omega
    · intro impossible
      exact False.elim (impossible magnitude)
  · have positive : 0 < n.val := by omega
    let count := UScalar.cast .U32 n
    have countVal : count.val = n.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have bound := nMeaning.1
      change n.val < 2 ^ 32
      omega
    obtain ⟨countPrev, prevCall, prevVal⟩ := spec_imp_exists
      (U32.sub_spec (x := count) (y := 1#u32) (by scalar_tac))
    dsimp only [count] at prevCall
    obtain ⟨whole, wholeCall, wholeVal⟩ := spec_imp_exists
      (U32.mul_spec (x := countPrev) (y := 64#u32) (by have bound := nMeaning.1; scalar_tac))
    obtain ⟨capacity, capacityCall, capacityVal⟩ := spec_imp_exists
      (U32.add_spec (x := whole) (y := 64#u32) (by have bound := nMeaning.1; scalar_tac))
    obtain ⟨previous, previousCall, previousVal⟩ := spec_imp_exists
      (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
    have inside : previous.val < (160#usize).val := by have bound := nMeaning.1; scalar_tac
    let j : Fin (160#usize).val := ⟨previous.val, inside⟩
    have predecessor : previous.val + 1 = n.val := by scalar_tac
    let word := limb a j
    have nonzero : word ≠ 0#u64 := nMeaning.2.2 j predecessor
    have nonzeroVal : word.val ≠ 0 := by intro zero; exact nonzero (UScalar.eq_of_val_eq zero)
    have logarithm : Nat.log 2 word.val < 64 :=
      Nat.log_lt_of_lt_pow nonzeroVal word.hmax
    have leadingVal := leading_count word nonzero
    obtain ⟨out, outCall, outVal⟩ := spec_imp_exists
      (U32.sub_spec (x := capacity) (y := core.num.U64.leading_zeros word) (by scalar_tac))
    have outValue : out.val = 64 * previous.val + Nat.log 2 word.val + 1 := by scalar_tac
    have total := prefix_suffix a n.val 160 nMeaning.1 le_rfl nMeaning.2.1
    have split := value_array_succ a j
    have smaller := prefix_bound a.val previous.val
    have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) word.val
    have topLe : word.val + 1 ≤ 2 ^ (Nat.log 2 word.val + 1) := top
    have productLe := Nat.mul_le_mul_left (radix ^ previous.val) topLe
    have power : 0 < radix ^ previous.val := pow_pos (by decide) _
    have magnitude : wordsValue a < 2 ^ out.val := by
      change value a.val 160 < _
      rw [total, ← predecessor, split]
      rw [outValue, Nat.add_assoc, pow_add, pow_mul]
      change value a.val previous.val + word.val * radix ^ previous.val <
        radix ^ previous.val * 2 ^ (Nat.log 2 word.val + 1)
      nlinarith
    have lower : 2 ^ (out.val - 1) ≤ wordsValue a := by
      have first := Nat.pow_log_le_self 2 nonzeroVal
      have weighted := Nat.mul_le_mul_left (radix ^ previous.val) first
      have decomposition : out.val - 1 = 64 * previous.val + Nat.log 2 word.val := by omega
      rw [decomposition, pow_add, pow_mul]
      change radix ^ previous.val * 2 ^ Nat.log 2 word.val ≤ value a.val 160
      rw [total, ← predecessor, split]
      nlinarith
    have bound : out.val ≤ 10240 := by have b := nMeaning.1; omega
    have read : Array.index_usize a previous = ok word := limb_read a previous inside
    simp only [lift, bind_tc_ok, prevCall, wholeCall, capacityCall,
      previousCall, read, outCall, spec_ok]
    exact ⟨bound, magnitude, fun _ => ⟨by omega, lower⟩⟩

theorem bits_spec (a : Words) :
    bits a ⦃ out => out.val ≤ 10240 ∧ wordsValue a < 2 ^ out.val ⦄ := by
  obtain ⟨out, call, bound, upper, _⟩ := spec_imp_exists (bits_bounds_spec a)
  rw [call, spec_ok]
  exact ⟨bound, upper⟩

theorem bits_positive_spec (a : Words) (nonzero : wordsValue a ≠ 0) :
    bits a ⦃ out => out.val ≤ 10240 ∧ wordsValue a < 2 ^ out.val ∧
      0 < out.val ∧ 2 ^ (out.val - 1) ≤ wordsValue a ⦄ := by
  obtain ⟨out, call, bound, upper, lower⟩ := spec_imp_exists (bits_bounds_spec a)
  rw [call, spec_ok]
  exact ⟨bound, upper, lower nonzero⟩

theorem bits_successful (a : Words) (out : U32) (called : bits a = ok out) :
    out.val ≤ 10240 ∧ wordsValue a < 2 ^ out.val := by
  have meaning := bits_spec a
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture
