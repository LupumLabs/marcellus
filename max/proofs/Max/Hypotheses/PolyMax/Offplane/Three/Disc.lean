import Max.Hypotheses.PolyMax.Offplane.Three.Triangle
import Mathlib.Analysis.Complex.Basic

/-! # The map of a triangle to the disc: definitions

Three sites p of the complex plane. A pair x of real numbers gives the
weights λ of `Triangle.weights` and the point z = Σ λᵢ pᵢ
(`Disc.point`). `Disc.map` is

  Ξ = Σ λᵢ (z − pᵢ) / conj (z − pᵢ),

the mean, for the weights, of the squares of the unit vectors from the
sites to the point. `Disc.inside` is the set of parameters with positive
weights, the open triangle. `Disc.area` is twice the signed area of the
triangle of the sites; it is not zero when the sites are not on one
line.

This file holds the definitions and one identity.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

/-- The point of the complex plane with barycentric weights `weights x` at the sites. -/
def point (p : Fin 3 → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∑ i, (weights x i : ℂ) * p i

/-- The sum of the weights times the quotients of the differences of the point and the
sites by their conjugates. -/
def map (p : Fin 3 → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∑ i, (weights x i : ℂ) * ((point p x - p i) / conj (point p x - p i))

/-- The parameters with positive weights. -/
def inside : Set (ℝ × ℝ) :=
  {x | ∀ i, 0 < weights x i}

/-- Twice the signed area of the triangle of the sites. -/
def area (p : Fin 3 → ℂ) : ℝ :=
  (conj (p 1 - p 0) * (p 2 - p 0)).im

/-- The point is the barycentre of the sites for its weights. -/
theorem point_sub (p : Fin 3 → ℂ) (x : ℝ × ℝ) :
    ∑ i, (weights x i : ℂ) * (point p x - p i) = 0 := by
  have one : ∑ i, (weights x i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum,weights_sum,Complex.ofReal_one]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
  exact sub_self _

end

end Max.Hypotheses.PolyMax.Offplane.Disc
