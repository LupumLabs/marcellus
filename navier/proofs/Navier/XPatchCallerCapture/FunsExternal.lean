import Navier.XPatchCallerCapture.Types
import Navier.XPatchReductionSource.FunsExternal
import Navier.Source.FunsExternal

namespace NavierXPatchCallerCapture

open Aeneas Aeneas.Std Result

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

abbrev cartesian.stokes3.Stokes3Budget.charge := NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge

private def mapSized {T U F : Type} (fn : core.ops.function.FnMut F T U) :
    (values : List T) → F → Result ({out : List U // out.length = values.length} × F)
  | [], state => ok (⟨[], rfl⟩, state)
  | value :: tail, state => do
    let (item, next) ← fn.call_mut state value
    let (rest, final) ← mapSized fn tail next
    ok (⟨item :: rest.val, by simp [rest.property]⟩, final)

/-- The callback runs in array order and the final private callback state is dropped. -/
def core.array.Array.map {T F U : Type} {N : Usize} (fn : core.ops.function.FnMut F T U)
    (values : Std.Array T N) (callback : F) : Result (Std.Array U N) := do
  let (mapped, _) ← mapSized fn values.val callback
  ok ⟨mapped.val, mapped.property.trans values.property⟩

end NavierXPatchCallerCapture
