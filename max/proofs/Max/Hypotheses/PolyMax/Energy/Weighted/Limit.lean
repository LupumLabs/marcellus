import Max.Hypotheses.PolyMax.Energy.Weighted.Annulus
import Max.Hypotheses.PolyMax.Energy.Weighted.Truncate
import Max.Hypotheses.PolyMax.Energy.Flux.Exhaust
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The flux law with a noncompact weight

The first derivative terms vanish on all moving annuli. The second
derivatives of the cutoffs retain exactly the weighted residues.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian Index
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {m : Fin n → ℝ} {M b : ℝ} {f g φ ψ : Space → ℝ}

private theorem cross_decay {c : Space} {l : Filter Space}
    (lim : Tendsto (fun x => dist x c * f x) l (𝓝 M))
    (decay : Tendsto (fun x => dist x c * ‖fderiv ℝ φ x‖) l (𝓝 0)) (v : Space) :
    Tendsto (fun x => dist x c ^ 2 * (f x * directional φ v x)) l (𝓝 0) := by
  have d : Tendsto (fun x => dist x c * directional φ v x) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t := decay.mul_const ‖v‖
    rw [zero_mul] at t
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) t
    rw [norm_mul, Real.norm_of_nonneg dist_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ φ x).le_opNorm v) dist_nonneg
  have t := lim.mul d
  rw [mul_zero] at t
  exact t.congr fun _ => by ring

theorem cutoff_integral_limit (hp : Function.Injective p) (ig : Integrable g)
    (smooth : ContDiff ℝ 2 ψ) (comp : HasCompactSupport ψ) (pos : ∀ x, 0 ≤ ψ x)
    (le : ∀ x, ψ x ≤ 1) (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) :
    Tendsto (fun t => ∫ x, g x * cutoff ψ p t x) (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ig.norm ?_
  · exact Eventually.of_forall fun t => ig.aestronglyMeasurable.mul
      (cutoff_smooth smooth p t).continuous.aestronglyMeasurable
  · filter_upwards [cutoff_good smooth comp pos le one hp] with t ht
    apply Eventually.of_forall
    intro x
    rw [norm_mul, Real.norm_of_nonneg (ht.2.2.1 x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_le pos le p t x)
  have away : ∀ᵐ x : Space, ∀ i, x ≠ p i := ae_all_iff.mpr fun i => volume.ae_ne (p i)
  filter_upwards [away] with x off
  apply tendsto_const_nhds.congr'
  filter_upwards [cutoff_one comp one p x off] with t ht
  rw [ht, mul_one]

theorem Law.truncate_limit (h : Law p m M f g) (w : Weight p φ b)
    (smooth : ContDiff ℝ 2 ψ) (comp : HasCompactSupport ψ) (pos : ∀ x, 0 ≤ ψ x)
    (le : ∀ x, ψ x ≤ 1) (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (norm : (∫ y : Space, ‖y‖⁻¹ * (Δ ψ) y) = -4 * π) :
    Tendsto (fun t => ∫ x, f x * (Δ φ) x * cutoff ψ p t x) (𝓝[>] 0)
      (𝓝 ((∫ x, g x * φ x) - 4 * π * ((∑ i, m i * φ (p i)) - M * b))) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have source := cutoff_integral_limit h.distinct (w.integrable h.integrable) smooth comp pos le one
  have scale := cutoff_limit (m := fun i => m i * φ (p i)) (M := M * b)
    (h.measurable.mul w.continuous.measurable)
    (fun i => by
      simp_rw [← mul_assoc]
      exact (h.pole i).mul (w.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    (by simp_rw [← mul_assoc]; exact h.far.mul w.far) smooth comp one norm
  have cross (i : Fin 3) := first_cutoff_limit smooth comp one
    (h.measurable.mul (measurable_fderiv_apply_const ℝ φ (e i)))
    (fun j => cross_decay (h.pole j) (w.deriv_pole j) (e i))
    (cross_decay h.far (by simpa using w.deriv_far) (e i)) (e i)
  have lim := (source.sub scale).sub
    ((tendsto_finsetSum Finset.univ (fun i _ => (cross i).1)).const_mul 2)
  simp only [Finset.sum_const_zero, mul_zero, sub_zero] at lim
  apply lim.congr'
  filter_upwards [cutoff_good smooth comp pos le one h.distinct,
    eventually_all.mpr (fun i => (cross i).2)] with t ht active
  exact (h.truncate w ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 e active).symm

/-- Green's identity with point residues and a boundary term at infinity. -/
theorem Law.weighted (h : Law p m M f g) (w : Weight p φ b)
    (int : Integrable fun x => f x * (Δ φ) x) :
    (∫ x, g x * φ x) = (∫ x, f x * (Δ φ) x) +
      4 * π * ((∑ i, m i * φ (p i)) - M * b) := by
  obtain ⟨ψ, smooth, pos, le, one, comp, norm⟩ := exists_radial
  exact (sub_eq_iff_eq_add.mp (tendsto_nhds_unique
    (h.truncate_limit w smooth comp pos le one norm)
    (cutoff_integral_limit h.distinct int smooth comp pos le one)))

end
end Max.Hypotheses.PolyMax.Energy.Flux
