import Max.Hypotheses.PolyMax.Offplane.Side.Unit
import Max.Hypotheses.PolyMax.Offplane.Side.Wall
import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Plane

/-! # Sweeping a point source onto the perpendicular wall

Use orthogonal coordinates along the axis and the plane normal. The density includes
the change of area from these coordinates and has unit mass. Its potential equals
that of the source throughout the opposite open half-space, including points away
from the plane of the sites.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e s x : Space} {b : ℝ} {k l : Fin n}

/-- The density on the coordinates σ of the wall of the sweep of a unit charge at s: half
the distance between sites k and l, times the distance -⟪e, s - p k⟫ / ‖e‖ from s to the
wall, over 2π times the cubed distance from s to the point of the wall. -/
def poisson (p : Fin n → Space) (k l : Fin n) (e v s : Space) (σ : ℝ × ℝ) : ℝ :=
  ‖p l - p k‖ / 2 * (-⟪e, s - p k⟫ / ‖e‖) / (2 * Real.pi * dist s (wall p k l v σ) ^ 3)

/-- For a point s with ⟪e, s - p k⟫ ≤ 0 the density of its sweep is nonnegative. -/
theorem poisson_nonneg (below : ⟪e, s - p k⟫ ≤ 0) (σ : ℝ × ℝ) : 0 ≤ poisson p k l e v s σ := by
  have h := neg_nonneg.mpr below
  unfold poisson
  positivity

/-- For e orthogonal to v and to p l - p k and a point s with ⟪e, s - p k⟫ < 0, the density
of the sweep of s is a continuous function of the coordinates of the wall. -/
theorem poisson_continuous (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0)
    (below : ⟪e, s - p k⟫ < 0) : Continuous (poisson p k l e v s) := by
  apply Continuous.div continuous_const
  · exact continuous_const.mul ((continuous_const.dist wall_continuous).pow 3)
  intro σ
  have h := dist_pos.mpr (ne_wall hve perp below.ne σ)
  positivity

private theorem lift_height (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (z : ℝ × ℝ) (t : ℝ) :
    ⟪e, place p k l e z + t • v - p k⟫ / ‖e‖ = z.2 * ‖e‖ := by
  rw [lift_side hve perp]
  field_simp

private theorem lift_distance (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    dist (place p k l e z + t • v) (wall p k l v σ) =
      Real.sqrt ((‖p l - p k‖ / 2 * σ.1 - ‖p l - p k‖ / 2 * z.1) ^ 2 +
        (σ.2 - t) ^ 2 + (z.2 * ‖e‖) ^ 2) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := place p k l e z + t • v)
    (y := wall p k l v σ)), dist_lift_wall_sq hv level hve perp]
  congr 1
  ring

private theorem poisson_lift (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    poisson p k l e v (place p k l e z + t • v) σ =
      ‖p l - p k‖ / 2 * -(z.2 * ‖e‖) / (2 * Real.pi) /
        Real.sqrt ((‖p l - p k‖ / 2 * σ.1 - ‖p l - p k‖ / 2 * z.1) ^ 2 +
          (σ.2 - t) ^ 2 + (-(z.2 * ‖e‖)) ^ 2) ^ 3 := by
  rw [poisson, neg_div, lift_height hve perp e0, lift_distance hv level hve perp,
    neg_sq, div_div]

/-- A unit charge strictly below the wall gives unit mass in wall coordinates. -/
theorem poisson_mass (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) : (∫ σ, poisson p k l e v s σ) = 1 := by
  obtain ⟨z, t, rfl⟩ := lift_surj hv level kl hve perp e0 s
  have hδ : 0 < ‖p l - p k‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr kl.symm))
  have hc : 0 < -(z.2 * ‖e‖) := by
    rw [← lift_height hve perp e0 z t]
    exact neg_pos.mpr (div_neg_of_neg_of_pos below (norm_pos_iff.mpr e0))
  have hm := Sweep.kernel_mass hδ hc (‖p l - p k‖ / 2 * z.1, t)
  simp_rw [poisson_lift hv level hve perp e0,
    div_eq_mul_one_div (‖p l - p k‖ / 2 * -(z.2 * ‖e‖) / (2 * Real.pi))]
  rw [integral_const_mul, hm]
  rw [div_mul_div_cancel₀ (by positivity), div_self (mul_pos hδ hc).ne']

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and a point s with ⟪e, s - p k⟫ < 0, the density of
the sweep of s is integrable over the coordinates of the wall. -/
theorem poisson_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) : Integrable (poisson p k l e v s) := by
  apply Integrable.of_integral_ne_zero
  rw [poisson_mass hv level kl hve perp e0 below]
  exact one_ne_zero

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and a point s with ⟪e, s - p k⟫ < 0: the density of
the sweep of s times a continuous bounded function g of the coordinates of the wall is
integrable. -/
theorem poisson_mul_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (bound : ∀ σ, |g σ| ≤ C) : Integrable (fun σ => poisson p k l e v s σ * g σ) := by
  apply (poisson_integrable hv level kl hve perp e0 below).mul_bdd hg.aestronglyMeasurable
    (c := C)
  exact Filter.Eventually.of_forall fun σ => by simpa only [Real.norm_eq_abs] using bound σ

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0 and a point x with
0 < ⟪e, x - p k⟫: the density of the sweep of s times the potential at x of a unit charge at
the point of the wall is integrable. -/
theorem newton_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) :
    Integrable (fun σ => poisson p k l e v s σ * newton (wall p k l v σ) x) := by
  have hd : 0 < ⟪e, x - p k⟫ / ‖e‖ := div_pos above (norm_pos_iff.mpr e0)
  apply poisson_mul_integrable hv level kl hve perp e0 below (C := 1 / (⟪e, x - p k⟫ / ‖e‖))
  · exact continuous_const.div (continuous_const.dist wall_continuous)
      (fun σ => (dist_pos.mpr (ne_wall hve perp above.ne' σ)).ne')
  intro σ
  rw [abs_of_pos (newton_pos (ne_wall hve perp above.ne' σ))]
  exact one_div_le_one_div_of_le hd (height_le_dist hve perp x σ)

/-- The sweep of the potential. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b,
distinct sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s with
⟪e, s - p k⟫ < 0 and a point x with 0 < ⟪e, x - p k⟫: the integral over the wall of the
density of the sweep of s times the potential at x of a unit charge at the point of the wall
is the potential at x of a unit charge at s. -/
theorem swept_newton (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) :
    ∫ σ, poisson p k l e v s σ * newton (wall p k l v σ) x = newton s x := by
  obtain ⟨z₀, t₀, rfl⟩ := lift_surj hv level kl hve perp e0 s
  obtain ⟨z, t, rfl⟩ := lift_surj hv level kl hve perp e0 x
  let δ := ‖p l - p k‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr kl.symm))
  have hc : 0 < -(z₀.2 * ‖e‖) := by
    rw [← lift_height hve perp e0 z₀ t₀]
    exact neg_pos.mpr (div_neg_of_neg_of_pos below (norm_pos_iff.mpr e0))
  have hh : 0 < z.2 * ‖e‖ := by
    rw [← lift_height hve perp e0 z t]
    exact div_pos above (norm_pos_iff.mpr e0)
  have hi := Sweep.kernel_integral hδ hc hh (δ * z₀.1, t₀) (δ * z.1, t)
  have hr : Real.sqrt ((δ * z₀.1 - δ * z.1) ^ 2 + (t₀ - t) ^ 2 +
      (-(z₀.2 * ‖e‖) + z.2 * ‖e‖) ^ 2) =
      dist (place p k l e z + t • v) (place p k l e z₀ + t₀ • v) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := place p k l e z + t • v)
      (y := place p k l e z₀ + t₀ • v)), dist_lift_sq hv level hve perp]
    congr 1
    unfold δ
    ring
  simp only [newton, poisson_lift hv level hve perp e0, lift_distance hv level hve perp,
    ← div_eq_mul_one_div]
  exact hi.trans (congrArg (fun r : ℝ => 1 / r) hr)

end
end Max.Hypotheses.PolyMax.Offplane.Side
