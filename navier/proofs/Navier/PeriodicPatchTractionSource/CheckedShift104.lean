import Navier.PeriodicPatchTractionSource.Shift104

/-! The actual highest-bit admission guard supplies the fit fact. Callers do
not assume that a left shift fits the fixed magnitude storage. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.CheckedShift104

open SharedArithmetic (natDenote intDenote intDenote_eq signed)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def capacityCheck (position : reference.BitPosition) (shift : Usize) : Result Bool := do
  let limb ← reference.BitPosition.impl.limb position
  let scaled ← 64#usize * limb
  let bit ← reference.BitPosition.impl.bit position
  let bit ← lift (UScalar.cast .Usize bit)
  let highest ← scaled + bit
  let ending ← lift (Usize.checked_add highest shift)
  core.option.Option.is_none_or
    Integer.shift.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool ending ()

theorem capacityCheck_spec (position : reference.BitPosition) (shift : Usize)
    (limb_bound : position.limb.val < 104) (bit_bound : position.bit.val < 64) :
    capacityCheck position shift ⦃ rejected => rejected = false →
      64 * position.limb.val + position.bit.val + shift.val < 6656 ⦄ := by
  obtain ⟨scaled,multiply,multiplied⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := 64#usize) (y := position.limb) (by scalar_tac))
  have bit_value : (UScalar.cast .Usize position.bit).val = position.bit.val :=
    U32.cast_Usize_val_eq _
  obtain ⟨highest,add,added⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := scaled) (y := UScalar.cast .Usize position.bit) (by scalar_tac))
  obtain ⟨width,multiply_width,width_value⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := 64#usize) (y := 104#usize) (by scalar_tac))
  have width_exact : width.val = 6656 := by scalar_tac
  have highest_exact : highest.val = 64 * position.limb.val + position.bit.val := by scalar_tac
  unfold capacityCheck reference.BitPosition.impl.limb reference.BitPosition.impl.bit
  simp only [bind_tc_ok,multiply,lift,add]
  have checked_spec := Usize.checked_add_bv_spec highest shift
  cases checked : Usize.checked_add highest shift with
  | none =>
    simp only [core.option.Option.is_none_or,spec_ok]
    intro impossible
    cases impossible
  | some ending =>
    rw [checked] at checked_spec
    simp only [bind_tc_ok,core.option.Option.is_none_or,
      Integer.shift.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,LIMBS,
      multiply_width,spec_ok]
    intro admitted
    have less : ending < width := by simpa only [decide_eq_false_iff_not,not_le] using admitted
    scalar_tac

def shiftedResult (input : Integer) (shift : Usize) :
    Result (core.result.Result Integer SharedArithmetic.Error) := do
  let words ← Integer.shift_loop0 input.magnitude shift (Array.repeat 104#usize 0#u64) 0#usize
  let magnitude ← reference.Register.from_limbs words
  ok (.Ok { input with magnitude })

theorem shift_call (input : Integer) (shift : Usize) :
    Integer.shift input shift = (do
      let highest ← reference.Register.highest_bit input.magnitude
      match highest with
      | none => shiftedResult input shift
      | some position => do
        let rejected ← capacityCheck position shift
        if rejected then ok (.Err .Capacity) else shiftedResult input shift) := by
  unfold Integer.shift capacityCheck shiftedResult
  simp only [bind_assoc_eq,Shift104.second_loop_call]
  rfl

theorem shiftedResult_successful (input output : Integer) (shift : Usize)
    (actual : shiftedResult input shift = ok (.Ok output)) :
    natDenote output.magnitude = natDenote input.magnitude * 2 ^ shift.val % radix ^ 104 ∧
      output.negative = input.negative := by
  obtain ⟨words,called,equation⟩ := spec_imp_exists (Shift104.loop_zero_spec input.magnitude shift)
  unfold shiftedResult at actual
  rw [called,bind_tc_ok] at actual
  change ok (.Ok ({ input with magnitude := ⟨words⟩ } : Integer) :
    core.result.Result Integer SharedArithmetic.Error) = ok (.Ok output) at actual
  have same := core.result.Result.Ok.inj (Result.ok.inj actual)
  subst output
  exact ⟨equation,rfl⟩

theorem shifted_fits (number high shift width : Nat) (upper : number < 2 ^ (high + 1))
    (admitted : high + shift < 64 * width) : number * 2 ^ shift < radix ^ width := by
  have strict : number * 2 ^ shift < 2 ^ (high + 1 + shift) := by
    simpa only [pow_add] using Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos shift)
  have exponent : high + 1 + shift ≤ 64 * width := by omega
  have powers : (2 : Nat) ^ (high + 1 + shift) ≤ 2 ^ (64 * width) :=
    Nat.pow_le_pow_right Nat.zero_lt_two exponent
  simpa only [pow_mul] using Nat.lt_of_lt_of_le strict powers

theorem successful (input output : Integer) (shift : Usize)
    (actual : Integer.shift input shift = ok (.Ok output)) :
    natDenote output.magnitude = natDenote input.magnitude * 2 ^ shift.val ∧
      output.negative = input.negative := by
  obtain ⟨highest,called,top⟩ := spec_imp_exists (highest_bit_spec input.magnitude)
  rw [shift_call,SharedArithmetic.highest_call,called,bind_tc_ok] at actual
  cases highest with
  | none =>
    have empty : natDenote input.magnitude = 0 := top
    have shifted := shiftedResult_successful input output shift actual
    refine ⟨?_,shifted.2⟩
    simpa only [empty,zero_mul,Nat.zero_mod] using shifted.1
  | some position =>
    dsimp only at actual
    obtain ⟨rejected,guard,admitted⟩ := spec_imp_exists
      (capacityCheck_spec position shift top.1 top.2.1)
    rw [guard,bind_tc_ok] at actual
    cases rejected with
    | true => simp at actual
    | false =>
      change shiftedResult input shift = ok (.Ok output) at actual
      have shifted := shiftedResult_successful input output shift actual
      have fit := shifted_fits _ _ _ 104 top.2.2.2 (admitted rfl)
      exact ⟨by simpa only [Nat.mod_eq_of_lt fit] using shifted.1,shifted.2⟩

theorem signed_successful (input output : Integer) (shift : Usize)
    (actual : Integer.shift input shift = ok (.Ok output)) :
    intDenote output = intDenote input * (2 : ℤ) ^ shift.val := by
  have value := successful input output shift actual
  rw [intDenote_eq,intDenote_eq,value.1,value.2]
  cases input.negative <;> simp [signed]

end Navier.PeriodicPatchTractionSource.CheckedShift104
