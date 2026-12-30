import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # A new regular root from a small charge of either sign

At a fixed point with nonzero old field, solve the one-source equation
for the displacement of the additional site. That displacement tends to
zero. Its derivative contribution eventually dominates the entire old
Jacobian in every direction.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Insertion

open Electrostatics Conditioned.WeakSite Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ} {x w : Space} {c : ℝ}

theorem field_cons (a : Fin n → Space) (q : Fin n → ℝ) (b : Space) (c : ℝ) (x : Space) :
    field (Fin.cons b a) (Fin.cons c q) x = source c (x-b) + field a q x := by
  rw [field, Fin.sum_univ_succ, field]
  simp only [weight, Fin.cons_zero, Fin.cons_succ, source, dist_eq_norm]

theorem jacobian_cons (a : Fin n → Space) (q : Fin n → ℝ) (b : Space) (c : ℝ) (x v : Space) :
    jacobian (Fin.cons b a) (Fin.cons c q) x v =
      derivative c (x-b) v + jacobian a q x v := by
  rw [jacobian_apply, Fin.sum_univ_succ, jacobian_apply, derivative_apply]
  simp only [Fin.cons_zero, Fin.cons_succ, dist_eq_norm]

private theorem inverse_ne (hc : c ≠ 0) (hw : w ≠ 0) : inverse c w ≠ 0 := by
  intro eq
  apply hw
  rw [← source_inverse hc hw,eq,source,smul_zero]

private theorem inverse_limit (hw : w ≠ 0) :
    Tendsto (fun c : ℝ => inverse c w) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have cont : ContinuousAt (fun c : ℝ => Real.sqrt (|c| / ‖w‖)) 0 := by fun_prop
  have lim : Tendsto (fun c : ℝ => Real.sqrt (|c| / ‖w‖)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with c (hc : c ≠ 0)
  have eq := norm_source c (inverse_ne hc hw)
  rw [source_inverse hc hw] at eq
  have sq : |c| / ‖w‖ = ‖inverse c w‖^2 := by
    rw [eq]
    have pos := abs_pos.mpr hc
    field_simp
  rw [sq,Real.sqrt_sq (norm_nonneg _)]

def added (a : Fin n → Space) (q : Fin n → ℝ) (x : Space) (c : ℝ) : Space :=
  x - inverse c (-field a q x)

theorem added_limit (nz : field a q x ≠ 0) :
    Tendsto (added a q x) (𝓝[≠] 0) (𝓝 x) := by
  simpa only [added,sub_zero] using! (tendsto_const_nhds (x := x)).sub (inverse_limit (neg_ne_zero.mpr nz))

private theorem dominates (hw : w ≠ 0) (J : Space →L[ℝ] Space) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∀ v : Space, v ≠ 0 →
      derivative c (inverse c w) v + J v ≠ 0 := by
  have lim : Tendsto (fun c : ℝ => ‖J‖ * ‖inverse c w‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖J‖)).mul (inverse_limit hw).norm
  filter_upwards [lim.eventually (gt_mem_nhds (norm_pos_iff.mpr hw)), self_mem_nhdsWithin]
    with c small (hc : c ≠ 0)
  have ne := inverse_ne hc hw
  have eq := norm_source c ne
  rw [source_inverse hc hw] at eq
  have lt : ‖J‖ < |c| / ‖inverse c w‖^3 := by
    have pos := norm_pos_iff.mpr ne
    rw [pow_succ, ← div_div, ← eq]
    exact (lt_div_iff₀ pos).mpr small
  intro v hv zero
  have strict := (J.le_opNorm v).trans_lt (mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr hv))
  have bad := strict.trans_le (derivative_lower c ne v)
  rw [eq_neg_iff_add_eq_zero.mpr zero, norm_neg] at bad
  exact lt_irrefl _ bad

/-- The added charge creates a regular equilibrium exactly at x before
the global regularization. -/
theorem birth (off : ∀ i, x ≠ a i) (nz : field a q x ≠ 0) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, Nondegenerate (Fin.cons (added a q x c) a) (Fin.cons c q) x := by
  have ne := neg_ne_zero.mpr nz
  filter_upwards [dominates ne (jacobian a q x), self_mem_nhdsWithin] with c good (hc : c ≠ 0)
  have disp : x - added a q x c = inverse c (-field a q x) := sub_sub_cancel _ _
  have away (i : Fin (n+1)) : x ≠ Fin.cons (α := fun _ => Space) (added a q x c) a i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, ← sub_ne_zero, disp]
      exact inverse_ne hc ne
    · rw [Fin.cons_succ]
      exact off j
  refine ⟨⟨away,?_⟩,?_⟩
  · rw [field_cons, disp, source_inverse hc ne, neg_add_cancel]
  · let D := (jacobian (Fin.cons (added a q x c) a) (Fin.cons c q) x).toLinearMap
    have inj : Function.Injective D := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hv'
      apply good v hv'
      simpa only [D, ContinuousLinearMap.coe_coe, jacobian_cons, disp] using hv
    rw [fderiv_field away]
    exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

end
end Max.Hypotheses.PolyMax.Challenge.Insertion
