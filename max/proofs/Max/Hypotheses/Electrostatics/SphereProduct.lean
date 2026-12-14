import Max.Hypotheses.Electrostatics.SpherePolynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Products of spherical restrictions

Pull each polynomial back by radial normalization. The resulting functions
are real analytic on the connected complement of the origin, so vanishing
on one open patch implies vanishing on the whole sphere.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false

open NormedSpace Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem analytic_normalize {x : V} (hx : x ≠ 0) :
    AnalyticAt ℝ NormedSpace.normalize x := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hsq : AnalyticAt ℝ (fun y : V => ‖y‖ ^ 2) x := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (B.analyticAt_bilinear (x, x)).comp₂ analyticAt_id analyticAt_id
  have hlog : AnalyticAt ℝ (fun y : V => Real.log (‖y‖ ^ 2)) x :=
    (analyticAt_log (sq_pos_of_pos (norm_pos_iff.mpr hx))).fun_comp
      (f := fun y : V => ‖y‖ ^ 2) hsq
  have hnorm : AnalyticAt ℝ (fun y : V => ‖y‖) x := by
    apply ((hlog.div (analyticAt_const (v := (2 : ℝ))) two_ne_zero).rexp).congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    change Real.exp (Real.log (‖y‖ ^ 2) / 2) = ‖y‖
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (norm_pos_iff.mpr hy)]
  exact (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul analyticAt_id

variable [FiniteDimensional ℝ V] {m n : ℕ} {f g : V → ℝ}

private theorem analytic_polynomial (hf : f ∈ space V m) (x : V) :
    AnalyticAt ℝ f x := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun _ g _ => AnalyticAt ℝ g x) ?_ ?_ ?_ hf
  · intro r
    exact analyticAt_const
  · exact fun _ _ _ _ _ ha hb => ha.add hb
  · intro a ha _ _ _ hb
    obtain ⟨d, l, hl⟩ := mem_affine.mp ha
    rw [show a = fun y => d + l y from funext hl]
    exact (analyticAt_const.add (l.toContinuousLinearMap.analyticAt x)).mul hb

/-- A product vanishing everywhere on the unit sphere has a factor
vanishing everywhere on that sphere. -/
theorem product_zero (hV : Module.finrank ℝ V = 3) (hf : f ∈ space V m) (hg : g ∈ space V n)
    (zero : ∀ x, ‖x‖ = 1 → f x * g x = 0) :
    (∀ x, ‖x‖ = 1 → f x = 0) ∨ (∀ x, ‖x‖ = 1 → g x = 0) := by
  by_cases h : ∀ x, ‖x‖ = 1 → f x = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x, hx, hn⟩ := h
  have hne {y : V} (hy : ‖y‖ = 1) : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero)
  have hr : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, hV]
    norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank hr (0 : V)).isPreconnected
  have ha : AnalyticOnNhd ℝ (g ∘ NormedSpace.normalize) ({0}ᶜ : Set V) :=
    fun y hy => (analytic_polynomial hg _).comp (analytic_normalize hy)
  have hx' : f (NormedSpace.normalize x) ≠ 0 := by rwa [normalize_eq_self_of_norm_eq_one hx]
  have hlocal : g ∘ NormedSpace.normalize =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hfx := (analytic_polynomial hf _).fun_comp (analytic_normalize (hne hx))
    filter_upwards [hfx.continuousAt.eventually_ne hx', eventually_ne_nhds (hne hx)] with y hy hy'
    exact (mul_eq_zero.mp (zero _ (norm_normalize hy'))).resolve_left hy
  have hall := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc (hne hx) hlocal
  intro y hy
  simpa only [Function.comp_apply, normalize_eq_self_of_norm_eq_one hy] using hall (hne hy)

end Max.Hypotheses.Electrostatics.SpherePolynomial
