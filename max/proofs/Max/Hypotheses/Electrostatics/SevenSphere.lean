import Max.Hypotheses.Electrostatics.SevenLine
import Max.Hypotheses.Electrostatics.SevenPhysical
import Max.Hypotheses.Electrostatics.SevenPlane

/-! # Seven distinct spanning sites on a sphere have finitely many exceptional points

For fixed nonzero charges in dimension three, an infinite set would yield
infinitely many solutions in a complex projective plane of weights.
A triple boundary contact forces infinitely many solutions onto a
projective line, contradicting the possible coordinate incidences.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

namespace SevenSystem

/-- The algebraic obstruction allows arbitrary nonzero complex coefficients
and arbitrary choices of cube roots at different solutions. -/
theorem finite_ratios {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}
    (size : Fintype.card ι = 7) (dim : Module.finrank ℂ W = 3)
    (hs : Sparse W) (ha : ∀ i, a i ≠ 0) : ¬ Many W W a := by
  intro hm
  obtain ⟨L, lt, many⟩ := restrict_to_line dim hs ha hm
  exact no_line size dim hs ha lt many

end SevenSystem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ}

/-- No regularity hypothesis on the exceptional locus is needed. -/
theorem seven_cospherical_finite (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) {c : V} (hc : Center p c) :
    Set.Finite {x | Exceptional p q x} := by
  by_contra inf
  have sub : {x | Exceptional p q x} ⊆ {x | Exceptional p q x ∧ Kelvin.potential p q x = 0} := by
    obtain ⟨_, j, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
    intro x hx
    change Exceptional p q x at hx
    refine ⟨hx, ?_⟩
    rw [← Kelvin.second_moment hx c]
    simp only [dist_comm _ c, hc _ j, ← Finset.mul_sum, hx.2, mul_zero]
  obtain ⟨a, active, many⟩ :=
    SevenSystem.physical_reduction hq span (Set.Infinite.mono sub inf)
  have rank : Module.finrank ℂ (SevenSystem.relations p) = 3 := by
    rw [SevenSystem.relations, SevenSystem.finrank_complexify, SevenSystem.sphere_relations hc]
    exact SevenSystem.finrank_affine size dim span
  exact SevenSystem.finite_ratios size rank (SevenSystem.sparse_relations size hp) active many

end Max.Hypotheses.Electrostatics
