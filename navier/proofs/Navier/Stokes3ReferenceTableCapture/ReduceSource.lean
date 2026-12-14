import Navier.Stokes3ReferenceTableCapture.ReduceTail

/-! Actual call trace for the low-word rounding prefix. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.ReduceSource

set_option autoImplicit false

def trim (n : U128) (shift : U32) : Result (U128×Bool) := do
  if shift>=128#u32 then
    let highShift ← shift-128#u32
    let kept ← 0#u128 >>> highShift
    let dropped ← if n != 0#u128 then ok true else do
      let power ← 1#u128 <<< highShift
      let mask ← power-1#u128
      let remainder ← lift (0#u128 &&& mask)
      ok (remainder != 0#u128)
    ok (kept,dropped)
  else ShiftLow.run n shift

def choose (n : U128) (exponent : I64) (sticky : Bool) (length : U32) : Result (U128×I64×Bool) := do
  if length>dyadic.DYADIC_BITS then
    let shift ← length-dyadic.DYADIC_BITS
    let (kept,dropped) ← trim n shift
    ReduceTail.run kept exponent sticky dropped shift
  else ok (n,exponent,sticky)

def run (n : U128) (exponent : I64) (sticky : Bool) : Result (U128×I64×Bool) := do
  let length ← dyadic.bit_length 0#u128 n
  choose n exponent sticky length

inductive Calls (n : U128) (exponent : I64) (sticky : Bool) (m : U128) (e : I64) (lost : Bool) : Prop where
  | keep (length : U32) (countCall : dyadic.bit_length 0#u128 n=ok length)
      (short : ¬length>dyadic.DYADIC_BITS) (same : (n,exponent,sticky)=(m,e,lost)) : Calls n exponent sticky m e lost
  | cut (length shift : U32) (kept : U128) (dropped : Bool)
      (countCall : dyadic.bit_length 0#u128 n=ok length) (large : length>dyadic.DYADIC_BITS)
      (shiftCall : length-dyadic.DYADIC_BITS=ok shift)
      (trimCall : trim n shift=ok (kept,dropped))
      (tailCall : ReduceTail.run kept exponent sticky dropped shift=ok (m,e,lost)) :
      Calls n exponent sticky m e lost

theorem successful (n : U128) (exponent : I64) (sticky : Bool) (m : U128) (e : I64) (lost : Bool)
    (called : run n exponent sticky=ok (m,e,lost)) : Calls n exponent sticky m e lost := by
  unfold run at called
  obtain ⟨length,countCall,called⟩ := bind_successful (dyadic.bit_length 0#u128 n)
    (choose n exponent sticky) (m,e,lost) called
  unfold choose at called
  split at called
  next cut =>
    obtain ⟨shift,shiftCall,called⟩ := bind_successful (length-dyadic.DYADIC_BITS)
      (fun shift => do
        let (kept,dropped) ← trim n shift
        ReduceTail.run kept exponent sticky dropped shift) (m,e,lost) called
    obtain ⟨parts,trimCall,called⟩ := bind_successful (trim n shift)
      (fun (kept,dropped) => ReduceTail.run kept exponent sticky dropped shift) (m,e,lost) called
    rcases parts with ⟨kept,dropped⟩
    exact .cut length shift kept dropped countCall cut shiftCall trimCall called
  next cut =>
    exact .keep length countCall cut (Result.ok.inj called)

end Navier.Stokes3ReferenceTableCapture.ReduceSource
