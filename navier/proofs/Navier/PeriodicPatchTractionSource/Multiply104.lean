import Navier.PeriodicPatchTractionSource.Difference104

/-! Exact checked-word multiplication contact, followed by sign normalization. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Signed104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem multiply_call (input : Integer) (word : U64) (negative : Bool) :
    Integer.multiply input word negative = (do
      let returned ← NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.mul_word
        input.magnitude word
      finishUnsigned returned (input.negative != negative)) := by
  unfold Integer.multiply
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.mul_word
  rw [SharedArithmetic.mul_word_call,
    Navier.FreeSurfaceResponseResidualSource.RegisterOps.mul_word_call]
  generalize actual : NavierArithmeticSource.reference.Register.mul_word input.magnitude word = computation
  cases computation with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨magnitude,carry⟩
    change (if (carry != 0#u64) = true then ok (.Err .Capacity)
      else finishResult magnitude (input.negative != negative)) = (do
      let returned ← (if carry = 0#u64 then ok (.Ok magnitude) else ok (.Err ()) :
        Result (core.result.Result (reference.Register 104#usize) Unit))
      finishUnsigned returned (input.negative != negative))
    by_cases zero : carry = 0#u64
    · subst carry
      rfl
    · have nonzero : (carry != 0#u64) = true := by simp [zero]
      rw [if_pos nonzero,if_neg zero]
      rfl

theorem signed_xor_mul (first second : Nat) (negative other : Bool) :
    signed (negative != other) (first * second) =
      signed negative first * signed other second := by
  cases negative <;> cases other <;> simp [signed]

theorem multiply_successful (input output : Integer) (word : U64) (negative : Bool)
    (actual : Integer.multiply input word negative = ok (.Ok output)) :
    intDenote output = intDenote input * (if negative then -(word.val : ℤ) else word.val) ∧
      Normalized output := by
  obtain ⟨returned,called,equation⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.RegisterOps.mul_word_spec input.magnitude word)
  rw [multiply_call,called,bind_tc_ok] at actual
  cases returned with
  | Err error => cases actual
  | Ok magnitude =>
    change finishResult magnitude (input.negative != negative) = ok (.Ok output) at actual
    change natDenote magnitude = natDenote input.magnitude * word.val at equation
    have finished := finish_successful magnitude (input.negative != negative) output actual
    refine ⟨?_,finished.2.2⟩
    rw [finished.1,equation,signed_xor_mul,intDenote_eq]
    rfl

end Navier.PeriodicPatchTractionSource.Signed104
