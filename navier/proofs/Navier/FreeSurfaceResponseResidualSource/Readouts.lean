import Navier.FreeSurfaceResponseResidualSource.Funs
import Navier.Arithmetic.Register

/-! The actual public completed-evidence methods expose their private fields.
These copying identities alone do not establish completion, a positive
denominator, or a physical bound; those follow from the initialized producer. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic

namespace Navier.FreeSurfaceResponseResidualSource.Readouts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Charge := free_surface.response.residual.SquaredResidualCharge
abbrev Ratio := free_surface.response.residual.SquaredRatio
abbrev Chart := free_surface.response.residual.ResidualChart
abbrev Receipt := free_surface.response.Receipt
abbrev Register := NavierArithmeticSource.reference.Register 160#usize

def component (charge : Charge) (index : Fin 3) : Register :=
  charge.components.val[index.val]'(by rw [charge.components.property]; exact index.isLt)

theorem component_read (charge : Charge) (index : Usize) (inside : index.val < 3) :
    Array.index_usize charge.components index = ok (component charge ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec charge.components index (by simpa using inside))
  have exact_read : read = component charge ⟨index.val, inside⟩ := same
  simpa only [exact_read] using called

theorem numerator_call (ratio : Ratio) :
    free_surface.response.residual.SquaredRatio.impl.numerator ratio = ok ratio.numerator := rfl

theorem denominator_call (ratio : Ratio) :
    free_surface.response.residual.SquaredRatio.impl.denominator ratio = ok ratio.denominator := rfl

theorem receipt_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.impl.receipt charge = ok charge.receipt := rfl

theorem chart_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.impl.chart charge = ok charge.chart := rfl

theorem poloidal_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.poloidal charge =
      ok { numerator := component charge 0, denominator := charge.denominator } := by
  simp only [free_surface.response.residual.SquaredResidualCharge.poloidal,
    component_read charge 0#usize (by decide), bind_tc_ok]
  have index : (⟨(0#usize).val, by decide⟩ : Fin 3) = 0 := by
    apply Fin.ext
    scalar_tac
  exact congrArg (fun i : Fin 3 => ok (⟨component charge i, charge.denominator⟩ : Ratio)) index

theorem transverse_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.transverse charge =
      ok { numerator := component charge 1, denominator := charge.denominator } := by
  simp only [free_surface.response.residual.SquaredResidualCharge.transverse,
    component_read charge 1#usize (by decide), bind_tc_ok]
  have index : (⟨(1#usize).val, by decide⟩ : Fin 3) = 1 := by
    apply Fin.ext
    scalar_tac
  exact congrArg (fun i : Fin 3 => ok (⟨component charge i, charge.denominator⟩ : Ratio)) index

theorem kinematic_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.kinematic charge =
      ok { numerator := component charge 2, denominator := charge.denominator } := by
  simp only [free_surface.response.residual.SquaredResidualCharge.kinematic,
    component_read charge 2#usize (by decide), bind_tc_ok]
  have index : (⟨(2#usize).val, by decide⟩ : Fin 3) = 2 := by
    apply Fin.ext
    scalar_tac
  exact congrArg (fun i : Fin 3 => ok (⟨component charge i, charge.denominator⟩ : Ratio)) index

theorem total_call (charge : Charge) :
    free_surface.response.residual.SquaredResidualCharge.impl.total charge =
      ok { numerator := charge.total, denominator := charge.denominator } := rfl

def readRatio (ratio : Ratio) : Result (Register × Register) := do
  let numerator ← free_surface.response.residual.SquaredRatio.impl.numerator ratio
  let denominator ← free_surface.response.residual.SquaredRatio.impl.denominator ratio
  ok (numerator, denominator)

theorem ratio_readout (ratio : Ratio) :
    readRatio ratio = ok (ratio.numerator, ratio.denominator) := rfl

theorem poloidal_readout (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.poloidal charge >>= readRatio) =
      ok (component charge 0, charge.denominator) := by
  rw [poloidal_call]
  rfl

theorem transverse_readout (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.transverse charge >>= readRatio) =
      ok (component charge 1, charge.denominator) := by
  rw [transverse_call]
  rfl

theorem kinematic_readout (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.kinematic charge >>= readRatio) =
      ok (component charge 2, charge.denominator) := by
  rw [kinematic_call]
  rfl

theorem total_readout (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.impl.total charge >>= readRatio) =
      ok (charge.total, charge.denominator) := rfl

/-- A total rational interpretation, with no authority on a zero denominator.
The producer's successful completion theorem must establish positivity. -/
def ratioQ (ratio : Ratio) : ℚ :=
  (denote ratio.numerator : ℚ) / (denote ratio.denominator : ℚ)

def componentQ (charge : Charge) (index : Fin 3) : ℚ :=
  (denote (component charge index) : ℚ) / (denote charge.denominator : ℚ)

def totalQ (charge : Charge) : ℚ :=
  (denote charge.total : ℚ) / (denote charge.denominator : ℚ)

theorem poloidal_rational (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.poloidal charge >>=
      fun ratio => ok (ratioQ ratio)) = ok (componentQ charge 0) := by
  rw [poloidal_call]
  rfl

theorem transverse_rational (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.transverse charge >>=
      fun ratio => ok (ratioQ ratio)) = ok (componentQ charge 1) := by
  rw [transverse_call]
  rfl

theorem kinematic_rational (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.kinematic charge >>=
      fun ratio => ok (ratioQ ratio)) = ok (componentQ charge 2) := by
  rw [kinematic_call]
  rfl

theorem total_rational (charge : Charge) :
    (free_surface.response.residual.SquaredResidualCharge.impl.total charge >>=
      fun ratio => ok (ratioQ ratio)) = ok (totalQ charge) := rfl

end Navier.FreeSurfaceResponseResidualSource.Readouts
