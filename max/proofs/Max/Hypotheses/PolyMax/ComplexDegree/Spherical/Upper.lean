import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Split
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Assignment
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Upper

/-! # Counting the sign patterns requested by a spherical test -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus ComplexRoots
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Sheet Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {y : Space}

/-- One list of possible signings for all the real-position lifts. -/
theorem few_signs (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset (Fin n))
    (away : ∀ i, y ≠ p i) :
    ∃ S : Finset (Signs n), S.card ≤ (Angular.patterns n + 1) * 2^(n-s.card) ∧
      realMass p q s y ≤ ∑ v ∈ S, ({x | Nondegenerate p (charges q v) x}.ncard : ℝ) :=
  Angular.few_signs_of_requests p q (fun z => (kernel p s y z).re) (completions s) _ _
    (completion_bound s) (fun _ u off => assign off away s u)

/-- This estimate needs neither simplicity of the full complex fiber nor
any genericity assumption on the sites. -/
theorem real_upper (s : Finset (Fin n)) (away : ∀ i, y ≠ p i) {B : ℕ}
    (bound : ∀ v, {x | Nondegenerate p (charges q v) x}.encard ≤ (B : ℕ∞)) :
    realMass p q s y ≤ (((Angular.patterns n + 1) * 2^(n-s.card) * B : ℕ) : ℝ) :=
  Angular.upper_of_list bound (few_signs p q s away)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
