import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Sign labels on the pole-free real line -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ}

/-- The negative evaluations distinguish the real arcs between poles. -/
def arc (d : Fin n → ℝ) (z : ℂ) : Finset (Fin n) :=
  univ.filter fun j => (form (d j) z).re < 0

/-- Unrestricted slots carry no arc information. -/
def labels (d : Fin n → ℝ) (s : Finset (Fin b)) (y : Fin b → ℂ) (i : Fin b) :=
  if i ∈ s then arc d (y i) else ∅

end
end Max.Hypotheses.PolyMax.Projective
