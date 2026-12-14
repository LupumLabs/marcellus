import Navier.FreeSurfaceGeometrySource.Bridge
import Navier.FreeSurfaceGeometrySource.IntervalTotal

/-! All original signed Q48 radians return either a coordinate/radius pair or
a normal capacity refusal. No admitted-range premise or external conversion
oracle is needed for these termination statements. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.BridgeTotal

open free_surface.geometry Arithmetic TotalFlow

theorem wrap_total (lower : I128) :
    ∃ returned, kernel.wrap_turn lower = ok returned := by
  obtain ⟨remainder, remainderCall, _⟩ := spec_imp_exists
    (I128.rem_spec lower (y := 18446744073709551616#i128) (by decide))
  simp only [kernel.wrap_turn, Wrap.period_call, remainderCall, bind_tc_ok, lift]
  by_cases negative : remainder < 0#i128
  · rw [if_pos negative]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok wrapped =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      by_cases below : wrapped < 0#i128 <;>
        by_cases above : wrapped > UScalar.hcast .I128 core.num.U64.MAX <;>
        simp [below, above, free_surface.phase.TurnCoordinate.from_word]
  · rw [if_neg negative]
    by_cases above : remainder > UScalar.hcast .I128 core.num.U64.MAX <;>
      simp [negative, above, free_surface.phase.TurnCoordinate.from_word]

theorem coordinate_total (radians : Interval) :
    ∃ returned, kernel.coordinate radians = ok returned := by
  simp only [kernel.coordinate, Wrap.period_call, lift, bind_tc_ok]
  apply bind_total (FixedTotal.checked_total _)
  intro result
  cases result with
  | Err failure =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok low =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply bind_total (FixedTotal.checked_total _)
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok high =>
      simp only [bind_tc_ok, Bridge.tau_lower_call]
      apply bind_total (FixedTotal.floor_div_total low _)
      intro result
      cases result with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok lowFirst =>
        simp only [bind_tc_ok, Bridge.tau_upper_call]
        apply bind_total (FixedTotal.floor_div_total low _)
        intro result
        cases result with
        | Err failure =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok lowSecond =>
          obtain ⟨lower, lowerCall, _⟩ := minimum_value lowFirst lowSecond
          simp only [bind_tc_ok, lowerCall]
          apply bind_total (FixedTotal.ceil_div_total high _)
          intro result
          cases result with
          | Err failure =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          | Ok highFirst =>
            simp only [bind_tc_ok]
            apply bind_total (FixedTotal.ceil_div_total high _)
            intro result
            cases result with
            | Err failure =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            | Ok highSecond =>
              apply bind_total (FixedTotal.maximum_total highFirst highSecond)
              intro upper
              apply bind_total (FixedTotal.checked_total _)
              intro result
              cases result with
              | Err failure =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              | Ok width =>
                simp only [bind_tc_ok, Bridge.quantum_call]
                apply bind_total (FixedTotal.ceil_div_total width _)
                intro result
                cases result with
                | Err failure =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                | Ok error =>
                  simp only [bind_tc_ok, fixed.Enclosure.point]
                  apply bind_total (IntervalTotal.mul_total _ _)
                  intro result
                  cases result with
                  | Err failure =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                  | Ok radius =>
                    simp only [bind_tc_ok]
                    apply bind_total (wrap_total lower)
                    intro result
                    cases result with
                    | Err failure =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok coordinate => exact ⟨.Ok (coordinate, radius.upper), rfl⟩

#print axioms wrap_total
#print axioms coordinate_total

end Navier.FreeSurfaceGeometrySource.BridgeTotal
