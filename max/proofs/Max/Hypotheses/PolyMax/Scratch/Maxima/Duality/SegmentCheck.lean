import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPack
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPoly

/-! # Kernel sign certificates for the central band of the observation segment

The curvature determinant has degree bounds (42,68) in the variable and
marked ratios. Each packed digit has 512 bits, exceeding the proved total
coefficient bound. The inequalities concern the original real expressions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCheck

open SegmentPoly SegmentPack
open PackedExpr.E (h u)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem boundA : Pass 63 (2 * D h - A h) := by decide +kernel
private theorem boundB : Pass 63 (2 * D h - B h) := by decide +kernel
private theorem invertible : Pass 95 (solve h u) := by decide +kernel
private theorem pivot : Pass 255 (left h u) := by decide +kernel
private theorem full : Pass 511 (det h u) := by decide +kernel

variable {r t : ℝ}

theorem first (a : Band r) : A r < 2 * D r :=
  sub_pos.mp (positive a one_pos boundA)

theorem second (a : Band r) : B r < 2 * D r :=
  sub_pos.mp (positive a one_pos boundB)

theorem solve_pos (a : Band r) (ht : 0 < t) : 0 < solve r t := positive a ht invertible

theorem left_pos (a : Band r) (ht : 0 < t) : 0 < left r t := positive a ht pivot

theorem det_pos (a : Band r) (ht : 0 < t) : 0 < det r t := positive a ht full

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCheck
