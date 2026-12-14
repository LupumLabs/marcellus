import Navier.Stokes3MixedCoreCapture.Funs
import Navier.Stokes3RowIntervalCapture.Interval

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedCoreCapture

set_option autoImplicit false

theorem root_ceil_eq :
    cartesian.stokes3.certificate.observation.row.kernel.root_ceil =
      NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil :=
  rfl

theorem root_ceil_returns (x : I128) (nonneg : 0 ≤ x.val) (fit : x.val < (2 : Int) ^ 126) :
    ∃ out, cartesian.stokes3.certificate.observation.row.kernel.root_ceil x = ok out ∧
      0 ≤ out.val ∧ x.val ≤ out.val ^ 2 ∧ (0 < out.val → (out.val - 1) ^ 2 < x.val) ∧
      out.val ≤ (2 : Int) ^ 63 := by
  rw [root_ceil_eq]
  exact Navier.Stokes3RowIntervalCapture.root_ceil_returns x nonneg fit

theorem unsigned_abs_value (value : I32) (output : U32)
    (actual : core.num.I32.unsigned_abs value = ok output) :
    output.val = value.val.natAbs := by
  have classified := UScalar.tryMk_eq .U32 value.val.natAbs
  change UScalar.tryMk .U32 value.val.natAbs = ok output at actual
  rw [actual] at classified
  exact classified.1

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.root_ceil_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.root_ceil_returns

/-- info: 'NavierStokes3MixedCoreCapture.unsigned_abs_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.unsigned_abs_value
