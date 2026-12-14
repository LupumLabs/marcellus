import Navier.FreeSurfaceGeometrySource.QualifyTotal
import Navier.FreeSurfaceGeometrySource.RefineTotal

/-! Typed termination for the exact quality/refinement continuation appearing
in advance. This is a theorem about that expression, not an opaque replacement
of either emitted leaf. The transition theorem instantiates it at each call. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.TailTotal

open free_surface.geometry Arithmetic TotalFlow
open core.ops.control_flow (ControlFlow)

theorem tail_total (query : Query) (limits : free_surface.geometry.Limits)
    (current : search.Node) (state : search.Search) (meter : Meter) (middle : I128)
    (point : kernel.Point) (derivative : Interval) (gradient : Array Interval 2#usize)
    (limitsSound : Limits.Sound limits) :
    ∃ returned, (do
      let result ← search.qualify query current gradient
      let cf ← core.result.Result.Insts.CoreOpsTry.branch result
      match cf with
      | ControlFlow.Continue pair =>
        let (first, width) := pair
        match first with
        | none => do
          let (result, next) ← search.refine query limits current (middle, width) point derivative state
          ok (result, next, meter)
        | some first => ok (core.result.Result.Ok (some (.First first)), state, meter)
      | ControlFlow.Break residual => do
        let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option Outcome) GeometryRefusal.Insts.CoreConvertFromCapacity residual
        ok (result, state, meter)) =
        (ok returned : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) := by
  obtain ⟨result, qualifyCall⟩ := QualifyTotal.qualify_total query current gradient
  rw [qualifyCall, bind_tc_ok]
  cases result with
  | Err failure => exact ⟨_, rfl⟩
  | Ok pair =>
    rcases pair with ⟨first, width⟩
    cases first with
    | some first => exact ⟨_, rfl⟩
    | none =>
      obtain ⟨pair, refineCall⟩ := RefineTotal.refine_total query limits current
        (middle, width) point derivative state limitsSound
      rcases pair with ⟨result, next⟩
      refine ⟨(result, next, meter), ?_⟩
      change (do let pair ← search.refine query limits current (middle, width) point derivative state; _) = ok (result, next, meter)
      rw [refineCall, bind_tc_ok]
      rfl

#print axioms tail_total

end Navier.FreeSurfaceGeometrySource.TailTotal
