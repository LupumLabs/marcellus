import Max.Hypotheses.PolyMax.Energy.Scale.Flux
import Max.Hypotheses.PolyMax.Energy.Scale.Weight
import Max.Hypotheses.PolyMax.Energy.Representation
import Max.Hypotheses.PolyMax.Energy.Weighted.Comparison

/-! # The square-root flux in local units

The weight `U` converts the pole strengths and the asymptotic coefficient
to one. Its Laplacian against the square root of the field magnitude is
bounded above by three quarters of the nonnegative source of `W`.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

variable [NeZero n]

theorem weighted_integrable (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    Integrable (fun x => RootTest.density p q x * U p q x) :=
  (U_weight hp pos).integrable (root_law hp ⟨0, (pos 0).ne'⟩).integrable

/-- The dimensionless mass has a uniform upper bound independent of
charge ratios and site separation. -/
theorem weighted_total (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    (∫ x, RootTest.density p q x * U p q x) ≤ 7/4 * (4 * π * (n - 1 : ℝ)) := by
  have law := root_law hp (q := q) ⟨0, (pos 0).ne'⟩
  have h := law.upper (U_weight hp pos) ((W_total hp pos).1.const_mul (3/4))
    (fun _ hx => by
      rw [density_eq q hx]
      exact source_le pos hx)
  have a (i : Fin n) : √|q i| * U p q (p i) = 1 := by
    rw [abs_of_pos (pos i), U_pole hp q i, mul_inv_cancel₀ (Real.sqrt_pos.mpr (pos i)).ne']
  have b := total_pos pos
  simp only [integral_const_mul, (W_total hp pos).2, a, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    abs_of_pos b, mul_inv_cancel₀ (Real.sqrt_pos.mpr b).ne'] at h
  exact h.trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Energy.Scale
