import Navier.FreeSurfaceGeometrySource.Funs

/-! Cancellation is an arbitrary observation at the actual pure node boundary.
These source theorems make no assumption about a native atomic or its history.
They do not establish geometric inclusion or firstness. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Control

open free_surface.geometry

theorem cancelled_observation (meter : Meter) :
    Meter.observed meter true = ok (.Err .Cancelled, meter) := rfl

theorem cancelled_node (meter : Meter) :
    Meter.node meter true = ok (.Err .Cancelled, meter) := by
  simp [Meter.node, Meter.observed,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem cancelled_advance (query : Query) (limits : Limits) (rates : kernel.Rates)
    (state : search.Search) (meter : Meter) :
    search.advance query limits rates state meter true =
      if state.inspected >= limits.nodes then
        ok (.Ok (some (.Unresolved .Nodes state.«prefix» state.existence)), state, meter)
      else ok (.Err .Cancelled, state, meter) := by
  by_cases exhausted : state.inspected >= limits.nodes
  · conv_lhs => unfold search.advance; rw [if_pos exhausted]
    rw [if_pos exhausted]
    rfl
  · conv_lhs => unfold search.advance; rw [if_neg exhausted]
    rw [if_neg exhausted]
    rw [cancelled_node]
    rfl

#print axioms cancelled_observation
#print axioms cancelled_node
#print axioms cancelled_advance
#print axioms free_surface.geometry.kernel.point
#print axioms free_surface.geometry.search.advance

end Navier.FreeSurfaceGeometrySource.Control
