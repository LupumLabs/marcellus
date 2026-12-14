import Navier.Stokes3ReferenceTableCapture.Remainder

/-! Concrete low-word truncation executes its shift and mask without losing a source bit. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3ReferenceTableCapture.ShiftLow

set_option autoImplicit false

def run (n : U128) (shift : U32) : Result (U128×Bool) := do
  let right ← n >>> shift
  let complement ← 128#u32-shift
  let empty ← 0#u128 <<< complement
  let merged ← lift (right ||| empty)
  let power ← 1#u128 <<< shift
  let mask ← power-1#u128
  let remainder ← lift (n &&& mask)
  ok (merged,remainder != 0#u128)

theorem returns (n : U128) (shift : U32) (positive : 0<shift.val) (bounded : shift.val≤8) :
    ∃ right remainder : U128,
      run n shift=ok (right,remainder != 0#u128) ∧
      right.val=n.val/2^shift.val ∧ remainder.val=n.val%2^shift.val := by
  obtain ⟨right,rightCall,rightValue,_⟩ := spec_imp_exists (U128.ShiftRight_spec n shift (by omega))
  change right.val=n.val >>> shift.val at rightValue
  rw [Nat.shiftRight_eq_div_pow] at rightValue
  obtain ⟨complement,complementCall,complementValue⟩ := spec_imp_exists
    (U32.sub_spec (x:=128#u32) (y:=shift) (by scalar_tac))
  have complementBound : complement.val<128 := by have v:=complementValue.1;scalar_tac
  obtain ⟨empty,emptyCall,emptyValue,_⟩ := spec_imp_exists
    (U128.ShiftLeft_spec 0#u128 complement complementBound)
  have emptyZero : empty=0#u128 := UScalar.eq_of_val_eq (by simpa [Nat.shiftLeft_eq] using emptyValue)
  rw [emptyZero] at emptyCall
  have orZero : right ||| 0#u128=right := UScalar.eq_of_val_eq (by rw [UScalar.val_or];exact Nat.or_zero _)
  obtain ⟨power,powerCall,powerValue,_⟩ := spec_imp_exists (U128.ShiftLeft_spec 1#u128 shift (by omega))
  have powerExact : power.val=2^shift.val := by
    have small : 2^shift.val<2^128 := Nat.pow_lt_pow_right (by decide) (by omega)
    have p : power.val=2^shift.val % 340282366920938463463374607431768211456 := by
      simpa [Nat.shiftLeft_eq,U128.size,U128.numBits] using powerValue
    norm_num at small
    rwa [Nat.mod_eq_of_lt small] at p
  obtain ⟨mask,maskCall,maskValue⟩ := spec_imp_exists (U128.sub_spec
    (x:=power) (y:=1#u128) (by rw [powerExact];change 1≤2^shift.val;exact Nat.succ_le_of_lt (by positivity : 0<2^shift.val)))
  have maskExact : mask.val=2^shift.val-1 := by simpa [powerExact] using maskValue.1
  let remainder : U128 := n &&& mask
  have remainderValue : remainder.val=n.val%2^shift.val := by
    dsimp only [remainder]
    rw [UScalar.val_and,maskExact]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  refine ⟨right,remainder,?_,rightValue,remainderValue⟩
  unfold run
  rw [rightCall,bind_tc_ok,complementCall,bind_tc_ok,emptyCall,bind_tc_ok]
  simp only [lift,bind_tc_ok,orZero,powerCall,maskCall]
  rfl

theorem successful (n : U128) (shift : U32) (kept : U128) (dropped : Bool)
    (positive : 0<shift.val) (bounded : shift.val≤8)
    (called : run n shift=ok (kept,dropped)) :
    kept.val=n.val/2^shift.val ∧ ∃ word : U128,
      dropped=(word != 0#u128) ∧ word.val=n.val%2^shift.val := by
  obtain ⟨expected,word,expectedCall,value,remainder⟩ := returns n shift positive bounded
  have same := Result.ok.inj (expectedCall.symm.trans called)
  have first : expected=kept := congrArg Prod.fst same
  have second : (word != 0#u128)=dropped := congrArg Prod.snd same
  exact ⟨(congrArg UScalar.val first).symm.trans value,word,second.symm,remainder⟩

end Navier.Stokes3ReferenceTableCapture.ShiftLow
