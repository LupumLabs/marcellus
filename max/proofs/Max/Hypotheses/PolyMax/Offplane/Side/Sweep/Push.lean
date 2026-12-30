import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Point
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the sweep twice

One argument applies to both the inverse distance and the field component. Near
the evaluation point the signed height stays above half its original value, giving
a bound uniform along the entire wall. The direction may point out of the plane.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge MeasureTheory Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e s x : Space} {b : ℝ} {k l : Fin n}

/-- Differentiate a swept identity along a line. The derivative is written as
the negative of G for both applications. -/
private theorem swept_derivative (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0)
    (e0 : e ≠ 0) (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫)
    (ξ : Space) (F G : Space → Space → ℝ)
    (hi : ∀ y, 0 < ⟪e, y - p k⟫ →
      Integrable (fun σ => poisson p k l e v s σ * F (wall p k l v σ) y))
    (he : ∀ y, 0 < ⟪e, y - p k⟫ →
      (∫ σ, poisson p k l e v s σ * F (wall p k l v σ) y) = F s y)
    (hd : ∀ w (t : ℝ), x + t • ξ ≠ w →
      HasDerivAt (fun u : ℝ => F w (x + u • ξ)) (-G w (x + t • ξ)) t)
    (hc : Continuous (fun σ => G (wall p k l v σ) x))
    (hb : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ y w, r ≤ dist y w → |G w y| ≤ C) :
    Integrable (fun σ => poisson p k l e v s σ * G (wall p k l v σ) x) ∧
      (∫ σ, poisson p k l e v s σ * G (wall p k l v σ) x) = G s x := by
  let y (t : ℝ) := x + t • ξ
  let r := (⟪e, x - p k⟫ / ‖e‖) / 2
  have epos := norm_pos_iff.mpr e0
  have hr : 0 < r := half_pos (div_pos above epos)
  let U := {t : ℝ | r < ⟪e, y t - p k⟫ / ‖e‖}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    have cont : Continuous (fun t => ⟪e, y t - p k⟫ / ‖e‖) := by unfold y; fun_prop
    apply (isOpen_lt continuous_const cont).mem_nhds
    simp only [Set.mem_setOf_eq, y, zero_smul, add_zero]
    exact half_lt_self (div_pos above epos)
  have hy (t : ℝ) (ht : t ∈ U) : 0 < ⟪e, y t - p k⟫ :=
    (div_pos_iff_of_pos_right epos).mp (hr.trans ht)
  have dist_le (t : ℝ) (ht : t ∈ U) (σ : ℝ × ℝ) : r ≤ dist (y t) (wall p k l v σ) :=
    le_trans (le_of_lt ht) (height_le_dist hve perp _ σ)
  obtain ⟨C, hC⟩ := hb r hr
  let f (t : ℝ) (σ : ℝ × ℝ) := poisson p k l e v s σ * F (wall p k l v σ) (y t)
  let g (t : ℝ) (σ : ℝ × ℝ) := poisson p k l e v s σ * -G (wall p k l v σ) (y t)
  have fmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (f t) volume :=
    mem_of_superset hU fun t ht => (hi _ (hy t ht)).aestronglyMeasurable
  have fint : Integrable (f 0) := hi _ (hy 0 (mem_of_mem_nhds hU))
  have gmeas : AEStronglyMeasurable (g 0) volume := by
    simp only [g, y, zero_smul, add_zero]
    exact ((poisson_continuous hve perp below).mul hc.neg).aestronglyMeasurable
  have gbound : ∀ᵐ σ ∂volume, ∀ t ∈ U, ‖g t σ‖ ≤ poisson p k l e v s σ * C := by
    refine Eventually.of_forall fun σ t ht => ?_
    have hp := poisson_nonneg (v := v) (l := l) below.le σ
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hC _ _ (dist_le t ht σ)) hp
  have hdiff : ∀ᵐ σ ∂volume, ∀ t ∈ U, HasDerivAt (f · σ) (g t σ) t := by
    refine Eventually.of_forall fun σ t ht => ?_
    exact (hd _ _ (ne_wall hve perp (hy t ht).ne' σ)).const_mul _
  obtain ⟨ig, dg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU fmeas fint gmeas
    gbound ((poisson_integrable hv level kl hve perp e0 below).mul_const C) hdiff
  have heq : (fun t => F s (y t)) =ᶠ[𝓝 (0 : ℝ)] fun t => ∫ σ, f t σ :=
    mem_of_superset hU fun t ht => (he _ (hy t ht)).symm
  have xs : x ≠ s := by rintro rfl; exact (lt_asymm above below)
  have ds := hd s 0 (by simpa only [zero_smul, add_zero])
  have key := (dg.congr_of_eventuallyEq heq).unique ds
  simp only [g, y, zero_smul, add_zero, mul_neg, integral_neg, neg_inj] at ig key
  exact ⟨integrable_neg_iff.mp ig, key⟩

private theorem push_sweep (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0)
    (e0 : e ≠ 0) (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * push (wall p k l v σ) x ξ) ∧
      (∫ σ, poisson p k l e v s σ * push (wall p k l v σ) x ξ) = push s x ξ := by
  refine swept_derivative hv level kl hve perp e0 below above ξ newton
    (fun w y => push w y ξ) (fun _ => newton_integrable hv level kl hve perp e0 below)
    (fun _ => swept_newton hv level kl hve perp e0 below) (fun _ _ => newton_hasDerivAt) ?_ ?_
  · exact (((continuous_const.sub wall_continuous).inner continuous_const).div
      ((continuous_const.dist wall_continuous).pow 3)
      (fun σ => pow_ne_zero _ (dist_pos.mpr (ne_wall hve perp above.ne' σ)).ne'))
  intro r hr
  refine ⟨‖ξ‖ / r ^ 2, fun y w hw => ?_⟩
  exact (abs_push_le (dist_pos.mp (hr.trans_le hw)) ξ).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hr.le hw _))

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0, a point x with
0 < ⟪e, x - p k⟫ and a direction ξ: the density of the sweep of s times the component along
ξ of the field at x of a unit charge at the point of the wall is integrable. -/
theorem push_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * push (wall p k l v σ) x ξ) :=
  (push_sweep hv level kl hve perp e0 below above ξ).1

/-- The sweep of the field. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct
sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s with
⟪e, s - p k⟫ < 0, a point x with 0 < ⟪e, x - p k⟫ and a direction ξ: the integral over the
wall of the density of the sweep of s times the component along ξ of the field at x of a
unit charge at the point of the wall is that of a unit charge at s. -/
theorem swept_push (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    ∫ σ, poisson p k l e v s σ * push (wall p k l v σ) x ξ = push s x ξ :=
  (push_sweep hv level kl hve perp e0 below above ξ).2

private theorem bend_sweep (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0)
    (e0 : e ≠ 0) (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * bend (wall p k l v σ) x ξ) ∧
      (∫ σ, poisson p k l e v s σ * bend (wall p k l v σ) x ξ) = bend s x ξ := by
  refine swept_derivative hv level kl hve perp e0 below above ξ
    (fun w y => push w y ξ) (fun w y => bend w y ξ)
    (fun _ hy => push_integrable hv level kl hve perp e0 below hy ξ)
    (fun _ hy => swept_push hv level kl hve perp e0 below hy ξ)
    (fun _ _ => push_hasDerivAt) ?_ ?_
  · have hd (σ : ℝ × ℝ) := (dist_pos.mpr (ne_wall hve perp above.ne' σ)).ne'
    have hw := wall_continuous (p := p) (k := k) (l := l) (v := v)
    unfold bend
    fun_prop (disch := intro σ; exact pow_ne_zero _ (hd σ))
  intro r hr
  refine ⟨4 * ‖ξ‖ ^ 2 / r ^ 3, fun y w hw => ?_⟩
  exact (abs_bend_le (dist_pos.mp (hr.trans_le hw)) ξ).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hr.le hw _))

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0, a point x with
0 < ⟪e, x - p k⟫ and a direction ξ: the density of the sweep of s times the second
derivative along ξ of the potential at x of a unit charge at the point of the wall is
integrable. -/
theorem bend_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * bend (wall p k l v σ) x ξ) :=
  (bend_sweep hv level kl hve perp e0 below above ξ).1

/-- The sweep of the second derivative. For a unit vector v, the sites in the plane
⟪v, ·⟫ = b, distinct sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s
with ⟪e, s - p k⟫ < 0, a point x with 0 < ⟪e, x - p k⟫ and a direction ξ: the integral over
the wall of the density of the sweep of s times the second derivative along ξ of the
potential at x of a unit charge at the point of the wall is that of a unit charge at s. -/
theorem swept_bend (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    ∫ σ, poisson p k l e v s σ * bend (wall p k l v σ) x ξ = bend s x ξ :=
  (bend_sweep hv level kl hve perp e0 below above ξ).2

end
end Max.Hypotheses.PolyMax.Offplane.Side
