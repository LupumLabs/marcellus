import Max.Hypotheses.Electrostatics.KernelJetsGram
import Max.Hypotheses.Electrostatics.KernelJetsReduction

/-! # Finite witnesses for the remaining upper degrees -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic Polynomial
open scoped RealInnerProductSpace

/-- A positive outer measure. Repetitions are allowed, and weights
need no normalization. The Gram form tests the entire upper layer. -/
structure OuterWitness (j : ℕ) where
  count : ℕ
  site : Fin count → UnitNode Ambient
  mass : Fin count → ℝ
  positive : ∀ i, 0 < mass i
  support : ∀ i, xy (site i).val = 0 ∨ (site i).val 2 ^ 2 ≤ 1/10
  horizontal : ∑ i, mass i * R (site i).val = 0
  deficit : ∑ i, mass i * P₄ ((site i).val 2) < 0
  zonal : ℝ[X]
  eigen : Latitude.Circle.Legendre.Eigen (j+1) zonal
  degree : zonal.natDegree ≤ j+1
  pole : zonal.eval 1 = 1
  gram : (∑ i, mass i * ∑ k, mass k * zonal.eval ⟪(site i).val,(site k).val⟫) = 0

/-- The horizontal moment vanishes, so there is no bound on B here. -/
theorem OuterWitness.negative {j : ℕ} (w : OuterWitness j) (B : ℝ)
    {h : Ambient → ℝ} (hh : Band.Layer j h) :
    ∃ u : UnitNode Ambient, (xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/10) ∧
      P₄ (u.val 2) + B * R u.val + h u.val < 0 := by
  have zero := gram_annihilates w.eigen w.degree w.pole w.site w.mass w.gram hh
  by_contra! pos
  have nonneg : 0 ≤ ∑ i, w.mass i *
      (P₄ ((w.site i).val 2) + B * R (w.site i).val + h (w.site i).val) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.positive i).le (pos _ (w.support i))
  simp only [mul_add, Finset.sum_add_distrib, zero, mul_left_comm (w.mass _) B,
    ← Finset.mul_sum, w.horizontal, mul_zero, add_zero] at nonneg
  exact w.deficit.not_ge nonneg

/-- Finite data suffice for the unbounded equivalence. The index j is
one less than the physical degree. -/
theorem pair_iff_of_witnesses {s : ℝ} (hs : 0 ≤ s)
    (finite : ∀ j : ℕ, Even (j+1) → 12 ≤ j+1 → j+1 ≤ 110 → Nonempty (OuterWitness j)) :
    (∃ i j, i ≤ j ∧ StripPair i j s) ↔ s < threshold := by
  apply pair_iff_of_residual hs
  intro j even lo hi B h _ hh
  obtain ⟨w⟩ := finite j even lo hi
  obtain ⟨u,hu,neg⟩ := w.negative B hh
  exact ⟨u,hu,neg.le⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
