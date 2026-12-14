import Navier.FreeSurfaceGeometrySource.TailTotal
import Navier.FreeSurfaceGeometrySource.RefineControl

/-! The exact post-quality continuation changes neither the metered-work
frame nor the already charged inspection count. Numerical acceptance is a
separate theorem. Each property follows from the actual called leaves. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.TailControl

open free_surface.geometry Arithmetic
open core.ops.control_flow (ControlFlow)

theorem tail_post (query : Query) (limits : free_surface.geometry.Limits)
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
        (ok returned : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search × Meter)) ∧
      returned.2.1.inspected = state.inspected ∧ returned.2.2 = meter := by
  obtain ⟨result, qualifyCall⟩ := QualifyTotal.qualify_total query current gradient
  rw [qualifyCall, bind_tc_ok]
  cases result with
  | Err failure => exact ⟨_, rfl, rfl, rfl⟩
  | Ok pair =>
    rcases pair with ⟨first, width⟩
    cases first with
    | some first => exact ⟨_, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨pair, refineCall, sameInspected⟩ := RefineControl.refine_post query limits current
        (middle, width) point derivative state limitsSound
      rcases pair with ⟨result, next⟩
      refine ⟨(result, next, meter), ?_, sameInspected, rfl⟩
      change (do let pair ← search.refine query limits current (middle, width) point derivative state; _) = ok (result, next, meter)
      rw [refineCall, bind_tc_ok]
      rfl

#print axioms tail_post

end Navier.FreeSurfaceGeometrySource.TailControl
