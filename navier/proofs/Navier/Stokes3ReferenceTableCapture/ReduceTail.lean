import Navier.Stokes3ReferenceTableCapture.ShiftLow

/-! The source exponent adjustment and sticky merge retain their exact operands. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.ReduceTail

set_option autoImplicit false

def run (n : U128) (exponent : I64) (sticky dropped : Bool) (shift : U32) : Result (U128×I64×Bool) := do
  let amount ← I64.Insts.CoreConvertFromU32.from shift
  let next ← exponent+amount
  let lost ← if dropped then ok true else ok sticky
  ok (n,next,lost)

theorem successful (n : U128) (exponent : I64) (sticky dropped : Bool) (shift : U32)
    (m : U128) (e : I64) (lost : Bool) (called : run n exponent sticky dropped shift=ok (m,e,lost)) :
    m=n ∧ e.val=exponent.val+(shift.val:Int) ∧ lost=(if dropped then true else sticky) := by
  obtain ⟨amount,castCall,castValue⟩ := Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns shift
  unfold run at called
  rw [castCall,bind_tc_ok] at called
  obtain ⟨next,addCall,called⟩ := bind_successful _ _ _ called
  have value := IScalar.tryMk_eq .I64 (exponent.val+amount.val)
  change IScalar.tryMk .I64 (exponent.val+amount.val)=ok next at addCall
  rw [addCall] at value
  have nextValue : next.val=exponent.val+(shift.val:Int) := by rw [value.1,castValue]
  cases dropped with
  | false =>
    change ok (n,next,sticky)=ok (m,e,lost) at called
    have same := Result.ok.inj called
    have first : n=m := congrArg Prod.fst same
    have second : next=e := congrArg (fun p : U128×I64×Bool => p.2.1) same
    have third : sticky=lost := congrArg (fun p : U128×I64×Bool => p.2.2) same
    exact ⟨first.symm,(congrArg IScalar.val second).symm.trans nextValue,third.symm⟩
  | true =>
    change ok (n,next,true)=ok (m,e,lost) at called
    have same := Result.ok.inj called
    have first : n=m := congrArg Prod.fst same
    have second : next=e := congrArg (fun p : U128×I64×Bool => p.2.1) same
    have third : true=lost := congrArg (fun p : U128×I64×Bool => p.2.2) same
    exact ⟨first.symm,(congrArg IScalar.val second).symm.trans nextValue,third.symm⟩

end Navier.Stokes3ReferenceTableCapture.ReduceTail
