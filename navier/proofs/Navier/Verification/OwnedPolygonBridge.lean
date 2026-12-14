import Navier.Arithmetic.OwnedPolygon
import Navier.EpisodeProducerSource.Funs

/-! The private producer uses the same emitted bounded copy and guard kernels. -/

namespace Navier.Verification.OwnedPolygonBridge

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.transport.periodic.audit.polygon
open NavierArithmeticSource.reference.transport.periodic.audit.affine.time.guard

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem capture_agrees (bound : PolygonBound) (budget : PolygonCaptureBudget) :
    NavierEpisodeProducerSource.reference.transport.periodic.audit.polygon.PolygonBound.capture bound budget =
      NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.capture bound budget := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem check_agrees (owned : OwnedPolygonBound) (cell : Std.Usize)
    (threshold : NavierArithmeticSource.reference.observation.Threshold) (budget : CellGuardBudget) :
    NavierEpisodeProducerSource.reference.transport.periodic.audit.polygon.OwnedPolygonBound.check_cell_guard
      owned cell threshold budget =
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.OwnedPolygonBound.check_cell_guard
      owned cell threshold budget := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

theorem polygon_agrees (model : NavierArithmeticSource.reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : NavierArithmeticSource.reference.history.AmountRadius)
    (budget : PolygonBudget) :
    NavierEpisodeProducerSource.reference.transport.periodic.audit.polygon.Periodic.polygon model slabs inherited budget =
    NavierArithmeticSource.reference.transport.periodic.audit.polygon.Periodic.polygon model slabs inherited budget := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    Lean.Meta.withTransparency .all do
      goal.applyRfl
      pure []

end Navier.Verification.OwnedPolygonBridge

/-- info: 'Navier.Verification.OwnedPolygonBridge.capture_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedPolygonBridge.capture_agrees
/-- info: 'Navier.Verification.OwnedPolygonBridge.check_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedPolygonBridge.check_agrees
/-- info: 'Navier.Verification.OwnedPolygonBridge.polygon_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.OwnedPolygonBridge.polygon_agrees
