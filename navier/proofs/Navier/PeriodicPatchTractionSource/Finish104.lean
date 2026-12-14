import Navier.PeriodicPatchTractionSource.Register104

/-! Successful signed operations of the emitted fixed-capacity implementation.
The checked unsigned loops supply equations; an arithmetic refusal supplies no
signed result and no fit premise is assumed from the caller. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Signed104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def finishResult (magnitude : reference.Register 104#usize) (negative : Bool) :
    Result (Aeneas.Std.core.result.Result Integer cartesian.stokes3.stress.patch.PatchTraction3Error) :=
  if negative then do
    let zero ← reference.Register.is_zero magnitude
    ok (.Ok { negative := (¬zero), magnitude })
  else ok (.Ok { negative := false, magnitude })

theorem finishResult_call (magnitude : reference.Register 104#usize) (negative : Bool) :
    finishResult magnitude negative = (do
      let value ← NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.signed magnitude negative
      ok (.Ok value)) := by
  obtain ⟨zero,called,_⟩ := spec_imp_exists (Navier.SourceProofs.Arithmetic.is_zero_spec magnitude)
  unfold finishResult NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.signed
  simp only [SharedArithmetic.zero_call,
    Navier.FreeSurfaceResponseResidualSource.RegisterOps.is_zero_call,called,bind_tc_ok]
  cases negative <;> rfl

theorem finish_successful (magnitude : reference.Register 104#usize) (negative : Bool) (output : Integer)
    (actual : finishResult magnitude negative = ok (.Ok output)) :
    intDenote output = signed negative (natDenote magnitude) ∧
      output.magnitude = magnitude ∧ Normalized output := by
  obtain ⟨expected,called,value,mag_eq,normalized⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.signed_value magnitude negative)
  rw [finishResult_call,called,bind_tc_ok] at actual
  have same : expected = output := Aeneas.Std.core.result.Result.Ok.inj (Result.ok.inj actual)
  subst output
  refine ⟨?_,mag_eq,?_⟩
  · simpa only [signed] using value
  · intro empty
    apply normalized
    simpa only [mag_eq] using empty


end Navier.PeriodicPatchTractionSource.Signed104
