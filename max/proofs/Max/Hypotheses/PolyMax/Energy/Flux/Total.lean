import Max.Hypotheses.PolyMax.Energy.Flux.Convergence

/-! # Net flux from the residues at finitely many sites and at infinity

Zero residue at infinity means ‖x‖ f(x) tends to zero. This holds for
f = √‖F‖ when F decays faster than the inverse square law. Neutrality
alone gives no such conclusion for the field-to-potential ratio.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f ψ : Space → ℝ} {m : Fin n → ℝ} {M : ℝ}

theorem cutoff_limit (meas : Measurable f)
    (pole : ∀ i, Tendsto (fun x => dist x (p i) * f x) (𝓝[≠] (p i)) (𝓝 (m i)))
    (far : Tendsto (fun x => dist x 0 * f x) (cocompact Space) (𝓝 M))
    (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (norm : (∫ y : Space, ‖y‖⁻¹ * (Δ ψ) y) = -4 * π) :
    Tendsto (fun t => ∫ x, f x * (Δ (cutoff ψ p t)) x) (𝓝[>] 0)
      (𝓝 (4 * π * ((∑ i, m i) - M))) := by
  obtain ⟨outer, outInt⟩ := test_far smooth compact one meas far
  have inner (i : Fin n) := test_near smooth compact one meas (pole i)
  have lim := (outer.comp tendsto_inv_nhdsGT_zero).sub
    (tendsto_finsetSum Finset.univ (fun i _ => (inner i).1))
  rw [norm, ← Finset.sum_mul, show M * (-4 * π) - (∑ i, m i) * (-4 * π) =
    4 * π * ((∑ i, m i) - M) by ring] at lim
  refine lim.congr' ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually outInt,
    eventually_all.mpr (fun i => (inner i).2)] with t ext int
  exact (test_cutoff smooth f p ext int).symm

end
end Max.Hypotheses.PolyMax.Energy.Flux
