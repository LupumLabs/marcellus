import Max.Hypotheses.Electrostatics.PreparedSupport

/-! # A fixed grid on which every prescribed fiber misses the Morse locus -/

namespace Max.Hypotheses.Electrostatics.OneCharge

set_option autoImplicit false
open Filter Topology Module SpherePolynomial

private abbrev E := EuclideanSpace ℝ (Fin 3)

theorem degree_eight :
    finrank ℝ (topDirections E 8) = 17 ∧
    ∃ p : Fin 481 → E, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      Unisolvent p 19 ∧ ∀ L : topDirections E 8, ∀ᶠ t : ℝ in 𝓝 0,
        (∀ r, Realizes p r L t → ¬ Morse p r) ∧
        ∃ q, Normalized q ∧ Realizes p q L t ∧
          ∀ x, (Equilibrium p q x ∧ ¬ Nondegenerate p q x) ↔ x = 0 := by
  have dim : finrank ℝ E = 3 := by simp [E]
  obtain ⟨p, hp, hu, grid, h⟩ := exists_prepared_support (D := 8) (N := 481)
    (EuclideanSpace.basisFun (Fin 3) ℝ) (by decide) (by decide)
  refine ⟨topDirections_finrank dim (by decide), p, hp, hu, grid, fun L => ?_⟩
  filter_upwards [h L] with t ht
  obtain ⟨q, hq, hr⟩ := ht
  exact ⟨fun _ h => (h.center dim (by decide) hu).2.2,
    q, hq.normalized, hr, hq.singular_iff⟩

end Max.Hypotheses.Electrostatics.OneCharge
