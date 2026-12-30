import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Trace

/-! # The principal homogeneous field of a harmonic gradient at a zero -/

namespace Max.Hypotheses.PolyMax

open Filter Topology Asymptotics

set_option autoImplicit false

/-- The first nonzero homogeneous term, with radial convergence of the
rescaled derivative. -/
structure Principal (f : Space → Space) (x : Space) (H : Space → Space) (k : ℕ) : Prop where
  pos : 0 < k
  analytic : ∀ y, AnalyticAt ℝ H y
  hom : ∀ (r : ℝ) y, H (r • y) = r ^ k • H y
  symm : ∀ y u v, inner ℝ (fderiv ℝ H y u) v = inner ℝ u (fderiv ℝ H y v)
  trace : ∀ y, LinearMap.trace ℝ Space (fderiv ℝ H y).toLinearMap = 0
  nontrivial : ∃ y, H y ≠ 0
  error : (fun y => f (x + y) - H y) =o[𝓝 0] (fun y : Space => ‖y‖ ^ k)
  deriv : ∀ y, Tendsto (fun t : ℝ => (t ^ (k-1))⁻¹ • fderiv ℝ f (x + t • y))
    (𝓝[>] 0) (𝓝 (fderiv ℝ H y))

end Max.Hypotheses.PolyMax
