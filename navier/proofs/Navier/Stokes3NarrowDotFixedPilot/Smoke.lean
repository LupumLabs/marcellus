import Navier.Stokes3NarrowDotFixedPilot.Funs

/-! Exact signature checks and small reductions of the untouched emitted model. -/

open Aeneas Aeneas.Std Result

namespace Navier.Stokes3NarrowDotFixedPilot.Smoke

open NavierStokes3NarrowDotFixedPilot
open NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate

abbrev tryFrom := NavierStokes3NarrowDotFixedPilot.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from
abbrev checkedNeg := NavierStokes3NarrowDotFixedPilot.core.num.I128.checked_neg
abbrev branch {T : Type} (value : Option T) :=
  _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch value
abbrev fromResidual := _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual

theorem tryFromIntError_shared : (Std.U128 → Result (core.result.Result Std.I128 core.num.error.TryFromIntError)) =
    (Std.U128 → Result (core.result.Result Std.I128 Unit)) := rfl

theorem tryFrom_binding (value : Std.U128) :
    (∀ word, IScalar.tryMkOpt .I128 (Int.ofNat value.val) = some word →
      tryFrom value = ok (.Ok word)) ∧
    (IScalar.tryMkOpt .I128 (Int.ofNat value.val) = none →
      tryFrom value = ok (.Err ())) := by
  unfold tryFrom NavierStokes3NarrowDotFixedPilot.I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  constructor
  · intro word returned
    rw [returned]
  · intro returned
    rw [returned]

theorem checkedNeg_binding (value : Std.I128) :
    checkedNeg value = ok (IScalar.tryMkOpt .I128 (-value.val)) := rfl

theorem branch_binding (T : Type) : (show Option T →
    Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
      from @branch T) = @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch T := rfl

theorem fromResidual_binding : (show ∀ T : Type, Option core.convert.Infallible → Result (Option T)
      from fromResidual) = _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual := rfl

theorem branch_some {T : Type} (value : T) : branch (some value) = ok (.Continue value) := rfl

theorem branch_none (T : Type) : branch (none : Option T) = ok (.Break none) := rfl

theorem residual_none (T : Type) : fromResidual T none = ok none := rfl

theorem residual_total (T : Type) (residual : Option core.convert.Infallible) :
    fromResidual T residual = ok none := by
  cases residual with
  | none => rfl
  | some impossible => nomatch impossible

example : Slice Std.I128 → Array arithmetic.CertificateRational 3#usize →
    Result (Option Std.I128) := reference.narrow_dot

end Navier.Stokes3NarrowDotFixedPilot.Smoke

/-- info: 'NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.reference.narrow_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.reference.narrow_dot

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Smoke.branch_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Smoke.branch_some

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Smoke.branch_none' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Smoke.branch_none

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Smoke.residual_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Smoke.residual_total

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Smoke.tryFrom_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Smoke.tryFrom_binding

/-- info: 'Navier.Stokes3NarrowDotFixedPilot.Smoke.checkedNeg_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3NarrowDotFixedPilot.Smoke.checkedNeg_binding
