import Max.Hypotheses.PolyMax.Splitting.LeadingSeries

/-! # The order of a principal field is bounded by every nonzero jet

A finite radial limit at order m forces the diagonal coefficients of all
lower orders to vanish. Differentiation of a single term recovers the
vanishing of the full real jet.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology Leading

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Space → E} {x : Space} {k j : ℕ}

private theorem jet_zero_of_term_zero {p : FormalMultilinearSeries ℝ Space E}
    (hf : HasFPowerSeriesAt f p x) (zero : term p j = 0) :
    iteratedFDeriv ℝ j f x = 0 := by
  induction j generalizing E with
  | zero =>
    obtain ⟨r, hp⟩ := hf
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero, ← hp.coeff_zero (fun _ => 0)]
    exact congrFun zero 0
  | succ j ih =>
    obtain ⟨r, hp⟩ := hf
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_eq_zero]
    apply ih hp.fderiv.hasFPowerSeriesAt
    rw [← term_deriv, zero, fderiv_zero]

private theorem lower_jet_eq_zero (hf : AnalyticAt ℝ f x) (G : Space → E)
    (lim : ∀ y, Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • y)) (𝓝[>] 0) (𝓝 (G y)))
    (hj : j < k) : iteratedFDeriv ℝ j f x = 0 := by
  obtain ⟨p, hp⟩ := hf
  apply jet_zero_of_term_zero hp
  induction j using Nat.strong_induction_on with
  | h j ih =>
    funext y
    have h := radial hp (fun i hi => ih i hi (hi.trans hj)) y
    have hz : Tendsto (fun t : ℝ => t ^ (k - j)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hj)] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (k-j)
    have hs := hz.smul (lim y)
    rw [zero_smul] at hs
    apply tendsto_nhds_unique_of_eventuallyEq h hs
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [smul_smul, pow_sub₀ _ ht.ne' hj.le]
    field_simp

/-- For an analytic field at a zero, a principal degree cannot exceed
the order of a nonvanishing real derivative. -/
theorem Principal.order_le_of_jet {g H : Space → Space}
    (h : Principal g x H k) (hg : AnalyticAt ℝ g x) (zero : g x = 0)
    (hj : iteratedFDeriv ℝ j g x ≠ 0) : k ≤ j := by
  by_contra! ht
  apply hj
  cases j with
  | zero => rw [← norm_eq_zero, norm_iteratedFDeriv_zero, zero, norm_zero]
  | succ j =>
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_eq_zero]
    exact lower_jet_eq_zero hg.fderiv (fderiv ℝ H) h.deriv (by omega)

end Max.Hypotheses.PolyMax
