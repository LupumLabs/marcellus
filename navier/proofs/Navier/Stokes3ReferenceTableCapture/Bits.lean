import Navier.Stokes3ReferenceTableCapture.Scalar
import Mathlib.Tactic

/-! Exact low-word bit counts and their integer magnitude bounds. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3ReferenceTableCapture.Bits

set_option autoImplicit false

def length (n : Nat) : Nat := if n=0 then 0 else Nat.log 2 n+1

theorem length_le (n : U128) : length n.val ≤ 128 := by
  unfold length
  split
  · omega
  · have wordBound : n.val < 2^128 := n.hBounds
    have log := Nat.log_lt_of_lt_pow (by omega : n.val≠0) wordBound
    omega

theorem upper (n : Nat) : n < 2^(length n) := by
  by_cases zero : n=0
  · simp [length,zero]
  · simpa only [length,if_neg zero] using Nat.lt_pow_succ_log_self (by decide : 1<2) n

theorem lower (n : Nat) (nonzero : n≠0) : 2^(length n-1) ≤ n := by
  simpa only [length,if_neg nonzero,Nat.add_sub_cancel] using Nat.pow_log_le_self 2 nonzero

theorem bounded_length (n k : Nat) (bound : n < 2^k) : length n ≤ k := by
  by_cases zero : n=0
  · simp [length,zero]
  · have log := Nat.log_lt_of_lt_pow zero bound
    simp only [length,if_neg zero]
    omega

theorem leading_value (n : U128) :
    (core.num.U128.leading_zeros n).val = 128-length n.val := by
  have countBound := length_le n
  by_cases zero : n.val=0
  · have same : n=0#u128 := UScalar.eq_of_val_eq zero
    subst n
    rfl
  · have bvNonzero : n.bv ≠ (0 : BitVec 128) := by
      intro h
      apply zero
      exact congrArg BitVec.toNat h
    unfold core.num.U128.leading_zeros BitVec.leadingZeros
    change (if n.bv=0 then 128 else 128-Nat.log 2 n.val-1) % 2^32 = _
    rw [if_neg bvNonzero,Nat.mod_eq_of_lt (by omega)]
    simp only [length,if_neg zero]
    omega

theorem leading_count_returns (n : U128) : ∃ out,
    128#u32 - core.num.U128.leading_zeros n = ok out ∧ out.val=length n.val := by
  have count := leading_value n
  have bound := length_le n
  obtain ⟨out,called,value⟩ := spec_imp_exists (U32.sub_spec
    (x:=128#u32) (y:=core.num.U128.leading_zeros n) (by scalar_tac))
  exact ⟨out,called,by scalar_tac⟩

end Navier.Stokes3ReferenceTableCapture.Bits
