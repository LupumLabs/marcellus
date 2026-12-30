import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # A regular hit of a target line inside a plane -/

namespace Max.Hypotheses.PolyMax

set_option autoImplicit false

/-- Either orientation of the line suffices. Only the spatial
derivative within the plane is required to be invertible. -/
def PlanarHit (E : Submodule ℝ Space) (H : Space → Space) (b : Space) : Prop :=
  ∃ u : E, (H u = b ∨ H u = -b) ∧
    Function.Bijective (fderiv ℝ (fun v : E => E.orthogonalProjectionOnto (H v)) u)

end Max.Hypotheses.PolyMax
