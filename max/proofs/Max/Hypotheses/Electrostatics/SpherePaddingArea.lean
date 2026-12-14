import Max.Hypotheses.Electrostatics.SphereBalanceArea
import Max.Hypotheses.Electrostatics.SpherePadding

/-! # Spherical area formulas of prescribed cardinality -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n k D N : ℕ}

/-- The rule retains the entire interpolation grid. The correction
preserves even its degree-`k` moments that are beyond area exactness. -/
theorem exists_area_quadrature_exact (e : OrthonormalBasis (Fin 3) ℝ V) (hn : n ≤ k)
    (size : (k + 1) ^ 2 + (n + 1) ^ 2 ≤ N) :
    ∃ p : Fin N → V, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      Set.range (Grid.node e (n := k)) ⊆ Set.range p ∧ Unisolvent p k ∧
      ∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := by
  obtain ⟨m, hm, p, hp, hu, sub, grid, w, hw, hs, rule⟩ := exists_area_quadrature e k n
  have hN : Fintype.card (Fin m) ≤ N := (Fintype.card_fin m).trans_le (hm.trans size)
  obtain ⟨q, hq, unit, keep, hgrid, v, hv, mass, preserve⟩ :=
    grid.pad_to hp hu hw (Grid.infinite_sphere e) hN
  exact ⟨q, hq, unit, sub.trans keep, hgrid, v, hv, mass.trans hs,
    fun f hf => (preserve f (mono hn hf)).trans (rule f hf)⟩

/-- The degree pair for the field obstruction and area products, for
every sufficiently large integer number of distinct sites. -/
theorem exists_balanced_grid_exact (e : OrthonormalBasis (Fin 3) ℝ V) (hD : 1 ≤ D)
    (size : (2 * D + 4) ^ 2 + (2 * D + 1) ^ 2 ≤ N) :
    ∃ p : Fin N → V, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      Unisolvent p (2 * D + 3) ∧ ∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ field p w 0 = 0 ∧
      ∀ f ∈ space V (2 * D), ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere := by
  obtain ⟨p, hp, unit, _, grid, w, hw, mass, rule⟩ :=
    exists_area_quadrature_exact (n := 2 * D) (k := 2 * D + 3) e (by omega) size
  exact ⟨p, hp, unit, grid, w, hw, mass, field_zero_of_area_quadrature unit (by omega) rule, rule⟩

end Max.Hypotheses.Electrostatics.SpherePolynomial
