import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralPoly

/-! # Kernel checks for the central separator

The trivariate determinant fits in degrees (39,15,9) after either change of
variables. Each digit in the packed evaluation has 128 bits. The checks below
include degree and coefficient bounds, and use only kernel reduction. The
resulting real statements concern the original untransformed polynomials.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralCheck

open PackedExpr PackedBox CentralPoly

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem diagonal_test : Pass 127 .free (a E.h E.u) := by decide +kernel
private theorem last_test : Pass 127 .free (F E.h E.u E.h) := by decide +kernel
private theorem pivot_test : Pass 127 .free (pivot E.h E.u E.h) := by decide +kernel
private theorem upper_test : Pass 127 .above (det E.h E.u E.z) := by decide +kernel
private theorem lower_test : Pass 127 .below (det E.h E.u E.z) := by decide +kernel

variable {h u z : ℝ}

/-- The first diagonal of the unshifted test is strictly positive. -/
theorem a_pos (p : Inside h u) : 0 < a h u :=
  positive p p.lo p.hi diagonal_test

/-- The last diagonal of the shifted matrix is positive at the contact. -/
theorem last_pos (p : Inside h u) : 0 < F h u h :=
  positive p p.lo p.hi last_test

/-- The Schur pivot is positive at the contact. -/
theorem pivot_pos (p : Inside h u) : 0 < pivot h u h :=
  positive p p.lo p.hi pivot_test

/-- Strict sign away from the prescribed contact for a nonzero test parameter. -/
theorem determinant (p : Inside h u) (lo : 0 < z) (hi : z < 1) :
    0 ≤ det h u z ∧ (det h u z = 0 → z = h) :=
  diagonal p lo hi upper_test lower_test

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralCheck
