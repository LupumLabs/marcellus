import Mathlib.Data.Real.Basic

/-! Exact integer numerators for the two one-sided gap values of a replay window. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

structure Affine where
  constant : ℤ
  a : ℤ
  b : ℤ
  deriving Repr, DecidableEq

/-- The threshold offset is already included in each numerator. -/
structure GapWindow where
  start : Affine
  finish : Affine
  scale : ℕ
  scale_pos : 0 < scale
  deriving Repr, DecidableEq

noncomputable def Affine.eval (x : Affine) (a b : ℝ) : ℝ :=
  (x.constant : ℝ) + a * (x.a : ℝ) + b * (x.b : ℝ)

/-- The offset is measured as a fraction of this window. The endpoints distinguish the
left and right numerical representations of a remesh from the same physical time. -/
noncomputable def GapWindow.value (w : GapWindow) (a b offset : ℝ) : ℝ :=
  ((1 - offset) * w.start.eval a b + offset * w.finish.eval a b) / (w.scale : ℝ)

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
