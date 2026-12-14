import Navier.Stokes3ReferenceTableCapture.FunsExternal
import Mathlib.Tactic

/-! Successful and refused checked signed narrowing at the captured width. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture

namespace Navier.Stokes3ReferenceTableCapture.Scalar

set_option autoImplicit false

theorem try_i32_returns (input : I64) : ∃ reply,
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from input = ok reply ∧
    match reply with
    | .Ok out => out.val=input.val ∧ IScalar.inBounds .I32 input.val
    | .Err _ => ¬ IScalar.inBounds .I32 input.val := by
  unfold I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  have meaning := IScalar.tryMkOpt_eq .I32 input.val
  cases called : IScalar.tryMkOpt .I32 input.val with
  | none => exact ⟨.Err (),rfl,by simpa only [called] using meaning⟩
  | some out => exact ⟨.Ok out,rfl,by simpa only [called] using meaning⟩

theorem try_i32_successful (input : I64) (out : I32)
    (called : I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from input=ok (.Ok out)) :
    out.val=input.val := by
  obtain ⟨reply,actual,meaning⟩ := try_i32_returns input
  rw [called] at actual
  cases actual
  exact meaning.1

theorem try_i32_refused (input : I64)
    (outside : ¬ IScalar.inBounds .I32 input.val) :
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from input = ok (.Err ()) := by
  obtain ⟨reply,called,meaning⟩ := try_i32_returns input
  cases reply with
  | Ok out => exact (outside meaning.2).elim
  | Err error => cases error; exact called

theorem try_i32_fitting (input : I64) (fits : IScalar.inBounds .I32 input.val) : ∃ out,
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from input=ok (.Ok out) ∧ out.val=input.val := by
  obtain ⟨reply,called,meaning⟩ := try_i32_returns input
  cases reply with
  | Ok out => exact ⟨out,called,meaning.1⟩
  | Err error => exact (meaning fits).elim

theorem signed_boundary_controls :
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (-2147483648)#i64=ok (.Ok (-2147483648)#i32) ∧
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from 2147483647#i64=ok (.Ok 2147483647#i32) ∧
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (-2147483649)#i64=ok (.Err ()) ∧
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from 2147483648#i64=ok (.Err ()) ∧
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from (-9223372036854775808)#i64=ok (.Err ()) ∧
    I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from 9223372036854775807#i64=ok (.Err ()) := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Navier.Stokes3ReferenceTableCapture.Scalar
