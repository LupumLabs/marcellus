import Navier.PeriodicPatchTractionSource.Multiply104

/-! The equal-sign source branch uses the canonical checked unsigned add. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Signed104

open SharedArithmetic (natDenote intDenote intDenote_eq signed Normalized)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem add_same_call (left right : Integer) (same : left.negative = right.negative) :
    Integer.add left right = (do
      let returned ← NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add
        left.magnitude right.magnitude
      finishUnsigned returned left.negative) := by
  unfold Integer.add
  rw [if_pos same,SharedArithmetic.clone_call,clone_spec,bind_tc_ok]
  unfold NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add
  rw [Navier.FreeSurfaceResponseResidualSource.RegisterOps.clone_call,bind_tc_ok,
    SharedArithmetic.add_call,
    Navier.FreeSurfaceResponseResidualSource.RegisterOps.overflowing_add_call]
  generalize actual : NavierArithmeticSource.reference.Register.overflowing_add left.magnitude right.magnitude = computation
  cases computation with
  | fail error => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨carry,magnitude⟩
    cases carry <;> rfl

theorem signed_same_add (first second : Nat) (negative : Bool) :
    signed negative (first + second) = signed negative first + signed negative second := by
  cases negative with
  | false => simp [signed]
  | true =>
    simp [signed]
    exact add_comm _ _

theorem add_same_successful (left right output : Integer) (same : left.negative = right.negative)
    (actual : Integer.add left right = ok (.Ok output)) :
    intDenote output = intDenote left + intDenote right := by
  obtain ⟨returned,called,equation⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.RegisterOps.add_spec left.magnitude right.magnitude)
  rw [add_same_call left right same,called,bind_tc_ok] at actual
  cases returned with
  | Err error => cases actual
  | Ok magnitude =>
    change finishResult magnitude left.negative = ok (.Ok output) at actual
    change natDenote magnitude = natDenote left.magnitude + natDenote right.magnitude at equation
    have finished := finish_successful magnitude left.negative output actual
    rw [finished.1,equation,signed_same_add,intDenote_eq,intDenote_eq,←same]

end Navier.PeriodicPatchTractionSource.Signed104
