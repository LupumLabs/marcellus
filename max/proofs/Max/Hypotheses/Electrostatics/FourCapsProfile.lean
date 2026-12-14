import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The three-source scalar profile on the unit sphere -/

namespace Max.Hypotheses.Electrostatics.FourCaps

set_option autoImplicit false

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The three denominators are positive on the unit sphere when each source
vector has norm less than one. -/
noncomputable def profile (b : Fin 3 → Point) (A : Fin 3 → ℝ) (p : Point) : ℝ :=
  ∑ i, A i / (Real.sqrt (1 - inner ℝ (b i) p)) ^ 3

end Max.Hypotheses.Electrostatics.FourCaps
