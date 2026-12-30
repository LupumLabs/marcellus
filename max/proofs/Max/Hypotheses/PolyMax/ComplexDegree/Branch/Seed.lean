import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Relation
import Max.Hypotheses.PolyMax.ComplexRoots.Branch

/-! # Limiting simple roots and their unique local branches -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n}

/-- The parameter of the strength pencil no longer affects the limiting system. -/
theorem Chart.frame_zero (c : Chart n) (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ) :
    c.frame p j b 0 = c.frame p j 0 0 := by
  have m : c.mass j b 0 = c.mass j 0 0 := by
    funext i
    simp only [Chart.mass, coeff_zero]
  cases c <;> simp only [Chart.frame, m]

/-- A candidate solution after one of the rescalings. -/
structure Seed (n : ℕ) where
  chart : Chart n
  point : Lift.Point n

namespace Seed

structure Valid (p : Fin n → Space) (j : Fin n) (s : Seed n) : Prop where
  weak : j ∉ s.chart.support
  nz : ∀ i, invDist s.point i ≠ 0
  simple : Simple (s.chart.frame p j 0 0).system s.point

variable {s : Seed n}

/-- On the chosen local branch both the existence and the uniqueness
neighborhoods are in scaled coordinates. -/
structure Branch (p : Fin n → Space) (j : Fin n) (b : Fin n → ℂ) (s : Seed n)
    (g : ℂ → Lift.Point n) : Prop where
  limit : Tendsto g (𝓝 0) (𝓝 s.point)
  simple : ∀ᶠ t in 𝓝 0, Simple (s.chart.frame p j b t).system (g t)
  unique : ∀ᶠ w in 𝓝 ((0 : ℂ), s.point), (s.chart.frame p j b w.1).system w.2 = 0 →
    g w.1 = w.2

theorem Valid.branch (h : Valid p j s) (b : Fin n → ℂ) :
    ∃ g : ℂ → Lift.Point n, Branch p j b s g := by
  have pen := s.chart.pencil p j b
  have base : Simple (s.chart.frame p j b 0).system s.point := by
    rw [Chart.frame_zero]
    exact h.simple
  obtain ⟨g, eq, an, simp, uniq⟩ := base.local_branch
    (F := fun t => (s.chart.frame p j b t).system) (t := 0) pen.analytic
  have lim : Tendsto g (𝓝 0) (𝓝 s.point) := eq ▸ an.continuousAt
  exact ⟨g, lim, simp, uniq⟩

end Seed

end
end Max.Hypotheses.PolyMax.ComplexDegree
