import Max.Hypotheses.PolyMax.Challenge.Record.Connection.Geometry
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # A uniform small-field annulus

At radius `r` about the fixed site, multiplying the field by `r²`
leaves the old field bounded and the correction proportional to
`t` times a function of `s / r` vanishing uniformly at zero. The
rescaled denominator is at least `t / 4`.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {e x : Space} {r t s τ : ℝ}


private theorem near_pole (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ≠ p i → ‖x-p i‖ ≤ R →
      (∀ k, ‖x-p i‖ ≤ ‖x-p k‖) ∧ ‖x-p i‖^2 * ‖field p q x‖ < |q i| + 1 := by
  have upper : ∀ᶠ x in 𝓝 (p i), x ≠ p i → ‖x-p i‖^2 * ‖field p q x‖ < |q i| + 1 := by
    have h := (Energy.Flux.pole_field hp q i).eventually
      (gt_mem_nhds (lt_add_one |q i|))
    simpa only [dist_eq_norm, mem_Iio, mem_compl_iff, mem_singleton_iff] using
      eventually_nhdsWithin_iff.mp h
  have near : ∀ᶠ x in 𝓝 (p i), ∀ k, ‖x-p i‖ ≤ ‖x-p k‖ := by
    refine eventually_all.mpr fun k => ?_
    by_cases eq : i = k
    · subst k
      exact Eventually.of_forall fun _ => le_rfl
    have c (j) : ContinuousAt (fun x => ‖x-p j‖) (p i) := by fun_prop
    have lt : ‖p i-p i‖ < ‖p i-p k‖ := by
      simpa using norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne eq))
    exact (tendsto_order.1 ((c i).sub (c k)).tendsto).2 0 (sub_neg.mpr lt) |>.mono
      fun _ h => (sub_neg.mp h).le
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (near.and upper)
  refine ⟨R/2,half_pos hR,fun x off hx => ?_⟩
  have small : dist x (p i) < R := by
    rw [dist_eq_norm]
    exact hx.trans_lt (half_lt_self hR)
  exact ⟨(h small).1,(h small).2 off⟩

private theorem low_field (he : ‖e‖ = 1) (hτ : 0 < τ)
    (near : ∀ k, ‖x-p i‖ ≤ ‖x-p k‖)
    (upper : ‖x-p i‖^2 * ‖field p q x‖ < |q i| + 1) (off : x ≠ p i)
    (tiny : |s| ≤ ‖x-p i‖/2)
    (small : ∀ u : Space, ‖u‖ = 1 → ‖radial e (s/‖x-p i‖) u - u‖ < τ/8)
    (big : 2 * |q i| ≤ t) (large : |q i| + 1 ≤ t * (τ/8)) :
    x ∈ smallField (shift p i e s) (split q i t) τ := by
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr off)
  obtain ⟨clear,low⟩ := shift_scale he hr rfl near tiny big
  obtain ⟨u,hu,hx⟩ := unit_radial (p i) x off
  have ht : 0 ≤ t := le_trans (by positivity) big
  refine ⟨clear, (mul_lt_mul_iff_right₀ (pow_pos hr 2)).mp ?_⟩
  have eq := shift_radial p q i e t hr (s/‖x-p i‖) hu
  rw [mul_div_cancel₀ _ hr.ne',hx] at eq
  have bound := norm_add_le (‖x-p i‖^2 • field p q x) (t • (radial e (s/‖x-p i‖) u - u))
  rw [← eq,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg ht] at bound
  linarith only [bound,upper,large,mul_le_mul_of_nonneg_left (small u hu).le ht,
    mul_le_mul_of_nonneg_left low hτ.le]

theorem annulus (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n)
    (he : ‖e‖ = 1) (hτ : 0 < τ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ (∀ k, p i + R • e ≠ p k) ∧
      ∀ᶠ t in atTop, ∀ (s : ℝ) (x : Space), 0 < ‖x-p i‖ → ‖x-p i‖ ≤ R →
        C * |s| ≤ ‖x-p i‖ → x ∈ smallField (shift p i e s) (split q i t) τ := by
  obtain ⟨R,hR,h⟩ := near_pole hp q i
  obtain ⟨η,hη,small⟩ := Metric.eventually_nhds_iff.mp
    (radial_near e (show 0 < τ/8 by positivity))
  refine ⟨R,max 2 (2/η),hR,lt_max_of_lt_left (by norm_num),?_,?_⟩
  · have eq : ‖p i + R • e - p i‖ = R := by
      rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg hR.le]
    have far := h _ (sub_ne_zero.mp (norm_pos_iff.mp (hR.trans_eq eq.symm)))
      eq.le
    exact fun k => sub_ne_zero.mp (norm_pos_iff.mp (hR.trans_le (eq.ge.trans (far.1 k))))
  filter_upwards [eventually_ge_atTop (2 * |q i|),
    eventually_ge_atTop ((|q i| + 1) / (τ/8))] with t big large s x hr hi lo
  have off := sub_ne_zero.mp (norm_pos_iff.mp hr)
  obtain ⟨near,upper⟩ := h x off hi
  have lower (c : ℝ) (hc : c ≤ max 2 (2/η)) : c * |s| ≤ ‖x-p i‖ :=
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans lo
  refine low_field he hτ near upper off (by linarith [lower _ (le_max_left _ _)])
    (small ?_) big ((div_le_iff₀ (by positivity : 0 < τ/8)).mp large)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr,div_lt_iff₀ hr]
  have h₂ := lower _ (le_max_right _ _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at h₂
  linarith [mul_pos hr hη]

end
end Max.Hypotheses.PolyMax.Challenge.Record
