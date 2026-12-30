import Max.Hypotheses.PolyMax.Energy.Ratio.Identity
import Max.Hypotheses.PolyMax.Genericity.Product

/-! # Endpoint limits for the field-to-potential ratio

The rescaled potential and field magnitude have limits given by a charge
and its absolute value. Near a pole the charge is local, and at infinity
it is the total charge. These limits hold for signed arrays too.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem pole_potential (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i) * Kelvin.potential p q x) (𝓝[≠] (p i)) (𝓝 (q i)) := by
  simp only [Kelvin.potential, Finset.mul_sum]
  have h (j : Fin n) : Tendsto (fun x => dist x (p i) * (q j / dist x (p j)))
      (𝓝[≠] (p i)) (𝓝 (if j = i then q i else 0)) := by
    split_ifs with e
    · subst j
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := dist_ne_zero.mpr (show x ≠ p i from hx)
      field_simp
    have h : ContinuousAt (fun x => dist x (p i) * (q j / dist x (p j))) (p i) :=
      (continuousAt_id.dist continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.dist continuousAt_const)
          (dist_ne_zero.mpr (hp.ne (Ne.symm e))))
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {p i}ᶜ))
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem pole_field (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun x => dist x (p i)^2 * ‖field p q x‖) (𝓝[≠] (p i)) (𝓝 |q i|) := by
  have h := (tendsto_pole_factor hp q i).sqrt
  rw [Real.sqrt_sq_eq_abs] at h
  apply h.congr
  intro x
  rw [show ‖field p q x‖^2 * dist x (p i)^4 = (dist x (p i)^2 * ‖field p q x‖)^2 by ring,
    Real.sqrt_sq (by positivity)]

private theorem far_distance (u : Space) :
    Tendsto (fun x => dist x 0 / dist x u) (cocompact Space) (𝓝 1) := by
  have h := tendsto_dist_right_cocompact_atTop u
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (h.const_div_atTop (dist 0 u))
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with x hx
  rw [Real.dist_eq, div_sub_one hx.ne', abs_div, abs_of_pos hx]
  apply div_le_div_of_nonneg_right _ hx.le
  rw [dist_comm x 0, dist_comm x u]
  exact abs_dist_sub_le _ _ _

theorem far_potential (p : Fin n → Space) (q : Fin n → ℝ) :
    Tendsto (fun x => dist x 0 * Kelvin.potential p q x) (cocompact Space) (𝓝 (∑ i, q i)) := by
  simp only [Kelvin.potential, Finset.mul_sum]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  simpa only [one_mul, div_mul_eq_mul_div, mul_div_assoc] using
    (far_distance (p i)).mul_const (q i)

theorem far_field (p : Fin n → Space) (q : Fin n → ℝ) :
    Tendsto (fun x => dist x 0 ^ 2 * ‖field p q x‖) (cocompact Space) (𝓝 |∑ i, q i|) := by
  have main (i : Fin n) :
      Tendsto (fun x => dist x 0 ^ 3 * weight p q x i) (cocompact Space) (𝓝 (q i)) := by
    simpa only [weight, one_pow, one_mul, div_pow, div_mul_eq_mul_div, mul_div_assoc] using
      ((far_distance (p i)).pow 3).mul_const (q i)
  have small (i : Fin n) :
      Tendsto (fun x => (dist x 0 ^ 2 * weight p q x i) • p i) (cocompact Space) (𝓝 0) := by
    have h := ((far_distance (p i)).pow 2).mul
      ((tendsto_dist_right_cocompact_atTop (p i)).const_div_atTop (q i))
    have t := h.smul (tendsto_const_nhds (x := p i))
    simp only [mul_zero, zero_smul] at t
    apply t.congr
    intro x
    rw [div_pow, div_mul_div_comm, weight, pow_succ (dist x (p i)) 2, mul_div_assoc]
  have h := (tendsto_finsetSum Finset.univ fun i _ => main i).abs
  have g := (tendsto_finsetSum Finset.univ fun i _ => small i).norm
  simp only [Finset.sum_const_zero, norm_zero] at g
  apply h.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ g
  intro x
  rw [Real.dist_eq, ← Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dist x 0 ^ 3),
    field_eq, ← Real.norm_eq_abs (∑ i, weight p q x i),
    pow_succ (dist x 0) 2, dist_zero_right,
    mul_assoc, mul_comm ‖x‖, ← norm_smul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  simp only [← smul_smul, ← Finset.smul_sum, norm_smul (‖x‖^2), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖x‖)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sub_sub_cancel] using abs_norm_sub_norm_le
    ((∑ i, weight p q x i) • x) ((∑ i, weight p q x i) • x - ∑ i, weight p q x i • p i)

private theorem limit_of_pos {l : Filter Space} {c : Space} {m : ℝ} (hm : 0 < m)
    (h : Tendsto (fun x => dist x c ^ 2 * ‖field p q x‖) l (𝓝 |m|))
    (g : Tendsto (fun x => dist x c * Kelvin.potential p q x) l (𝓝 m)) :
    Tendsto (fun x => dist x c * ratio p q x) l (𝓝 1) := by
  have t := h.div g hm.ne'
  rw [abs_of_pos hm, div_self hm.ne'] at t
  apply t.congr
  intro x
  by_cases e : dist x c = 0
  · simp [e]
  rw [Pi.div_apply, sq, mul_assoc, mul_div_mul_left _ _ e, ratio, mul_div_assoc]

theorem pole_limit (hp : Function.Injective p) (hq : ∀ i, 0 < q i) (i : Fin n) :
    Tendsto (fun x => dist x (p i) * ratio p q x) (𝓝[≠] (p i)) (𝓝 1) :=
  limit_of_pos (hq i) (pole_field hp q i) (pole_potential hp q i)

theorem far_limit [NeZero n] (hq : ∀ i, 0 < q i) :
    Tendsto (fun x => dist x 0 * ratio p q x) (cocompact Space) (𝓝 1) :=
  limit_of_pos (Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty)
    (far_field p q) (far_potential p q)

end
end Max.Hypotheses.PolyMax.Energy.Flux
