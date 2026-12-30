import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Separation

/-! # Fixed-strength folds at three noncollinear sites

For two critical equilibria with proportional site conormals, every
relative site vector solves the same two-dipole equation. The count in
`Planar.count` excludes three distinct solutions in the supporting plane.
Affine independence automatically rules out balanced equilibria.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

/-- Generic position translations separate the critical events of all
planar configurations with no balanced equilibrium on a given path. -/
theorem ae_simple_planar {n : ℕ} (hn : 3 ≤ n) (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Sites n) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, Function.Injective (a+path t) →
      Module.finrank ℝ (vectorSpan ℝ (Set.range (a+path t))) = 2 →
      (∀ x, Equilibrium (a+path t) q x → ∑ i, weight (a+path t) q x i ≠ 0) →
      Simple (fun s => (a+path s,q)) t := by
  filter_upwards [ae_simple_of_second q hq path sm] with a h
  intro t inj dim good
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  exact h t ⟨i,j,inj.ne (by simp [i,j])⟩ (Planar.second hn inj hq dim good)

/-- Three arbitrary nonzero strengths, including neutral triples. -/
theorem ae_simple_three (q : Fin 3 → ℝ) (hq : ∀ i, q i ≠ 0) (path : ℝ → Fin 3 → Space)
    (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin 3 → Space ∂volume, ∀ t, AffineIndependent ℝ (a+path t) →
      Simple (fun s => (a+path s,q)) t := by
  filter_upwards [ae_simple_planar (le_refl 3) q hq path sm] with a h
  intro t aff
  exact h t aff.injective (aff.finrank_vectorSpan (by simp))
    (fun _ root => Planar.imbalance aff hq root)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
