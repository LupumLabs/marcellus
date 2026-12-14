import Navier.Analysis.ShearColumnPhaseTicket

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false

def leftTicket : Ticket := by
  run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `sumBlocks fun _ _ =>
      pure (Lean.toExpr (propose .left))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem checked_left (i : ℕ) (hi : i < 16) : matchesBlock .left leftTicket i = true := by
  interval_cases i <;> decide +kernel

end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
