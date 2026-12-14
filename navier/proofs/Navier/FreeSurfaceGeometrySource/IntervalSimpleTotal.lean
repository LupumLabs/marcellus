import Navier.FreeSurfaceGeometrySource.FixedTotal
import Navier.FreeSurfaceGeometrySource.TotalFlow
import Navier.FreeSurfaceGeometrySource.Products
import Navier.FreeSurfaceGeometrySource.SqrtLoop

/-! Actual widening, midpoint and square-root leaves return typed results for
all represented endpoints. Ordering/inclusion premises are needed separately
for geometric authority, not for these fail-closed control statements. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.IntervalSimpleTotal

open free_surface.geometry Arithmetic TotalFlow

theorem expand_total (interval : Interval) (radius : I128) :
    ∃ returned, fixed.Enclosure.expand interval radius = ok returned := by
  simp only [fixed.Enclosure.expand, lift, bind_tc_ok]
  by_cases negative : radius < 0#i128
  · rw [if_pos negative]
    exact ⟨_, rfl⟩
  · rw [if_neg negative]
    apply bind_total (FixedTotal.checked_total (I128.checked_sub interval.lower radius))
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok lower =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      apply bind_total (FixedTotal.checked_total (I128.checked_add interval.upper radius))
      intro result
      cases result with
      | Err failure =>
        simp [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok upper => exact ⟨.Ok { lower, upper }, rfl⟩

theorem midpoint_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.midpoint interval = ok returned := by
  simp only [fixed.Enclosure.midpoint]
  apply bind_total (FixedTotal.width_total interval)
  intro result
  cases result with
  | Err failure =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok width =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨half, halfCall, _⟩ := IScalar.div_spec (x := width) (y := 2#i128)
      (by decide) (by scalar_tac)
    rw [halfCall, bind_tc_ok]
    simpa only [lift, bind_tc_ok] using FixedTotal.checked_total (I128.checked_add interval.lower half)

theorem sqrt_total (interval : Interval) :
    ∃ returned, fixed.Enclosure.sqrt interval = ok returned := by
  simp only [fixed.Enclosure.sqrt, lift, bind_tc_ok, Products.scale_call]
  by_cases negative : interval.lower < 0#i128
  · rw [if_pos negative]
    exact ⟨_, rfl⟩
  · rw [if_neg negative]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok first =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      apply bind_total (FixedTotal.checked_total _)
      intro result
      cases result with
      | Err failure =>
        simp [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok last =>
        simp only [bind_tc_ok]
        apply bind_total (SqrtLoop.sqrt_bounds_total first)
        intro result
        cases result with
        | Err failure =>
          simp [
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok lower =>
          rcases lower with ⟨lower, unusedUpper⟩
          simp only [bind_tc_ok]
          apply bind_total (SqrtLoop.sqrt_bounds_total last)
          intro result
          cases result with
          | Err failure =>
            simp [
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok upper =>
            rcases upper with ⟨unusedLower, upper⟩
            exact ⟨_, rfl⟩

#print axioms expand_total
#print axioms midpoint_total
#print axioms sqrt_total

end Navier.FreeSurfaceGeometrySource.IntervalSimpleTotal
