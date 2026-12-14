import Navier.Stokes3ViscosityProducerCapture.NarrowParts
import Navier.Stokes3ViscosityProducerCapture.LimbCapacity
import Navier.Stokes3ViscosityProducerCapture.LimbProduct

/-! The two actual low-word reads retain a bounded complete register value. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3ViscosityProducerCapture

namespace Navier.Stokes3ReferenceTableCapture.Packing

set_option autoImplicit false

def low128 (words : Words) : Result U128 := do
  let lo ← Array.index_usize words 0#usize
  let a ← lift (core.convert.num.FromU128U64.from lo)
  let hi ← Array.index_usize words 1#usize
  let b ← lift (core.convert.num.FromU128U64.from hi)
  let shifted ← b <<< 64#i32
  lift (a ||| shifted)

theorem low128_returns (words : Words) : ∃ out,
    low128 words=ok out ∧ out.val=value words.val 2 := by
  let lo := limb words (0 : Fin 160)
  let hi := limb words (1 : Fin 160)
  have lowCall : Array.index_usize words 0#usize=ok lo := limb_read words _ (by decide)
  have highCall : Array.index_usize words 1#usize=ok hi := limb_read words _ (by decide)
  obtain ⟨shifted,shiftCall,shiftValue,_⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec (core.convert.num.FromU128U64.from hi) 64#i32 (by decide) (by decide))
  have fit : hi.val*radix<2^128 := by
    have h : hi.val<2^64 := hi.hBounds
    have b := Nat.mul_lt_mul_of_pos_right h (by decide : 0<2^64)
    simpa only [radix,←pow_add] using b
  have shiftedExact : shifted.val=hi.val*radix := by
    have exactValue : shifted.val=(hi.val*radix) % 2^128 := by
      simpa [core.convert.num.FromU128U64.from_val_eq,Nat.shiftLeft_eq,U128.size,U128.numBits,radix] using shiftValue
    exact exactValue.trans (Nat.mod_eq_of_lt fit)
  refine ⟨core.convert.num.FromU128U64.from lo ||| shifted,?_,?_⟩
  · simp only [low128,lowCall,highCall,lift,bind_tc_ok,shiftCall]
  · rw [UScalar.val_or,core.convert.num.FromU128U64.from_val_eq,shiftedExact]
    have joined := Nat.two_pow_add_eq_or_of_lt (show lo.val<2^64 from lo.hBounds) hi.val
    have first := value_array_succ words (0 : Fin 160)
    have second := value_array_succ words (1 : Fin 160)
    change value words.val 1=value words.val 0+lo.val*radix^0 at first
    change value words.val 2=value words.val 1+hi.val*radix^1 at second
    rw [second,first]
    simpa only [value_zero,pow_zero,pow_one,mul_one,zero_add,radix,Nat.or_comm,Nat.add_comm,Nat.mul_comm] using joined.symm

theorem low128_successful (words : Words) (out : U128) (small : wordsValue words<2^128)
    (called : low128 words=ok out) : out.val=wordsValue words := by
  obtain ⟨actual,actualCall,meaning⟩ := low128_returns words
  have same : actual=out := Result.ok.inj (actualCall.symm.trans called)
  subst actual
  have suffix : ZeroSuffix words 2 := suffix_of_capacity words 2 (by simpa [radix,←pow_mul] using small)
  exact meaning.trans (LimbProduct.value_of_zeroSuffix words 2 (by decide) suffix).symm

theorem unequal_false (a b : Words)
    (called : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b=ok false) : a=b := by
  have arraySpec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
    a.to_slice b.to_slice (by intro x y; simp [core.cmp.impls.PartialEqU64.ne])
  obtain ⟨same,eqCall,meaning⟩ := spec_imp_exists arraySpec
  change core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b=ok same at eqCall
  unfold core.array.equality.PartialEqArray.ne at called
  rw [eqCall,bind_tc_ok] at called
  have yes : same=true := by cases same <;> simp_all
  have slices : a.to_slice=b.to_slice := meaning.mp yes
  rw [Slice.eq_iff] at slices
  exact Subtype.ext slices

end Navier.Stokes3ReferenceTableCapture.Packing
