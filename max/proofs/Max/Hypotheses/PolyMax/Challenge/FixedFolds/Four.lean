import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Separation
import Max.Hypotheses.PolyMax.Parametric.Independence

/-! # Generic fixed-strength translations through tetrahedra -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section


open MeasureTheory

/-- Four arbitrary active strengths, including the neutral case. Along almost
every translated path all critical events at tetrahedra are simple. -/
theorem ae_simple_four (q : Fin 4 → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin 4 → Space) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin 4 → Space ∂volume, ∀ t, AffineIndependent ℝ (a+path t) →
      Simple (fun s => (a+path s,q)) t := by
  filter_upwards [ae_simple_of_second q hq path sm,Parametric.ae_algebraicIndependent path sm]
    with a h independent
  intro t aff
  obtain ⟨s,hs,ind⟩ := independent t
  exact h t ⟨0,1,aff.injective.ne (by decide)⟩ (Four.second (by omega) ind aff hq)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
