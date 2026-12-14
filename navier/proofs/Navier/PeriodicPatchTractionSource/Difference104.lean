import Navier.PeriodicPatchTractionSource.Finish104

/-! Exact unsigned-subtraction contact, kept outside concrete array arithmetic. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Signed104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def finishUnsigned (returned : core.result.Result (reference.Register 104#usize) Unit)
    (negative : Bool) : Result (core.result.Result Integer SharedArithmetic.Error) :=
  match returned with
  | .Err _ => ok (.Err .Capacity)
  | .Ok magnitude => finishResult magnitude negative

theorem difference_call (left right : Integer) (negative : Bool) :
    Integer.difference left right negative = (do
      let returned ← NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract
        left.magnitude right.magnitude
      finishUnsigned returned negative) := by
  unfold Integer.difference
  dsimp only
  rw [Register104.difference_loop_call]
  unfold NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract
  dsimp only
  generalize actual : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.subtract_loop
    left.magnitude right.magnitude (Array.repeat 104#usize 0#u64) false 0#usize = computation
  cases computation with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨words,borrow⟩
    cases borrow <;> rfl

theorem difference_successful (left right output : Integer) (negative : Bool)
    (actual : Integer.difference left right negative = ok (.Ok output)) :
    intDenote output = signed negative (natDenote left.magnitude - natDenote right.magnitude) ∧
      natDenote output.magnitude + natDenote right.magnitude = natDenote left.magnitude ∧
      Normalized output := by
  obtain ⟨returned,called,equation⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.unsigned_subtract_spec
      left.magnitude right.magnitude)
  rw [difference_call,called,bind_tc_ok] at actual
  cases returned with
  | Err error => cases actual
  | Ok magnitude =>
    change finishResult magnitude negative = ok (.Ok output) at actual
    change natDenote magnitude + natDenote right.magnitude = natDenote left.magnitude at equation
    have difference : natDenote magnitude =
        natDenote left.magnitude - natDenote right.magnitude := by omega
    have finished := finish_successful magnitude negative output actual
    refine ⟨?_,?_,finished.2.2⟩
    · rw [finished.1,difference]
    · rw [finished.2.1]
      exact equation

end Navier.PeriodicPatchTractionSource.Signed104
