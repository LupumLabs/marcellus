import Max.Hypotheses.PolyMax.Spatial.Minimum
import Max.Hypotheses.PolyMax.Spatial.Nearest.Peak

/-! # Boundary masses in a positive harmonic quadrature rule

A boundary node consumes at least its weight times the peak factor
out of the total mass. An interior node makes the inequality strict.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Electrostatics SpherePolynomial MeasureTheory Finset

set_option autoImplicit false

variable {n k : ℕ} {u : Fin n → Space} {w : Fin n → ℝ} {a : Fin n}

private theorem mean_at_zero {g : Space → ℝ} (hg : g ∈ extensions k) :
    g 0 = ⨍ y, g y.val ∂(volume : Measure Space).toSphere := by
  obtain ⟨m, _, p, _, _, _, _, w, _, mass, exactness⟩ :=
    exists_area_quadrature (EuclideanSpace.basisFun (Fin 3) ℝ) 0 k
  rw [← exactness g hg.1, hg.2 m p w 0 (area_rule exactness), mass, one_mul]

/-- Sharp weight bound at a boundary node in a positive rule on the
closed unit ball. Equality forces the entire support onto the sphere. -/
theorem Rule.boundary_weight (rule : Rule u w 0 k) (pos : ∀ i, 0 < w i)
    (inside : ∀ i, ‖u i‖ ≤ 1) (ha : ‖u a‖ = 1) :
    w a * (peakFactor k : ℝ) ≤ ∑ i, w i ∧ (w a * (peakFactor k : ℝ) = ∑ i, w i → ∀ i, ‖u i‖ = 1) := by
  obtain ⟨f, hf, nonneg, active, peak⟩ := Nearest.exists_peak k ha
  obtain ⟨g, hg, trace⟩ := exists_extension hf
  have gt {v : Space} : ‖v‖ < 1 → 0 < g v :=
    strict_inside hg (fun y hy => (trace y hy).symm ▸ nonneg y hy)
      ⟨u a, ha, (trace _ ha).symm ▸ active⟩
  have gpos : 0 < g 0 := gt (by simp)
  have term (i) : 0 ≤ w i * g (u i) := by
    apply mul_nonneg (pos i).le
    rcases (inside i).eq_or_lt with e|lt
    · rw [trace _ e]
      exact nonneg _ e
    exact (gt lt).le
  have at_a : w a * g (u a) = w a * (peakFactor k : ℝ) * g 0 := by
    rw [trace _ ha, peak, mean_at_zero hg]
    have eq (y : Metric.sphere (0 : Space) 1) : g y.val = f y.val := trace _ (by simp)
    simp only [eq, mul_assoc]
  have total := hg.2 n u w 0 rule
  constructor
  · apply le_of_mul_le_mul_right _ gpos
    rw [← at_a, ← total]
    exact single_le_sum (fun i _ => term i) (mem_univ a)
  · intro eq i
    by_contra hn
    have ne : i ≠ a := by rintro rfl; exact hn ha
    have lt := single_lt_sum ne (mem_univ a) (mem_univ i)
      (mul_pos (pos i) (gt (lt_of_le_of_ne (inside i) hn))) (fun j _ _ => term j)
    rw [at_a, total, eq] at lt
    exact lt_irrefl _ lt

end Max.Hypotheses.PolyMax.Spatial
