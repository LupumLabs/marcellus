import Max.Hypotheses.PolyMax.Splitting.LeadingSeries

/-! # Principal homogeneous field at a zero of an analytic harmonic gradient

The analytic expansion yields a first nonzero diagonal coefficient. Its
derivative is also a leading coefficient, so symmetry and zero trace pass
to it by taking limits along rays.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology Leading

set_option autoImplicit false
noncomputable section

variable {f : Space → Space} {x : Space}

private theorem symm_limit {g : ℝ → Space →L[ℝ] Space} {L : Space →L[ℝ] Space}
    (lim : Tendsto g (𝓝[>] 0) (𝓝 L))
    (symm : ∀ᶠ t in 𝓝[>] 0, ∀ u v, inner ℝ (g t u) v = inner ℝ u (g t v)) (u v : Space) :
    inner ℝ (L u) v = inner ℝ u (L v) := by
  have ev (w : Space) : Tendsto (fun t => g t w) (𝓝[>] 0) (𝓝 (L w)) :=
    ((ContinuousLinearMap.apply ℝ Space w).continuous.tendsto _).comp lim
  exact tendsto_nhds_unique_of_eventuallyEq ((ev u).inner tendsto_const_nhds)
    (tendsto_const_nhds.inner (ev v)) (symm.mono fun _ h => h u v)

private theorem trace_limit {g : ℝ → Space →L[ℝ] Space} {L : Space →L[ℝ] Space}
    (lim : Tendsto g (𝓝[>] 0) (𝓝 L))
    (trace : ∀ᶠ t in 𝓝[>] 0, LinearMap.trace ℝ Space (g t).toLinearMap = 0) :
    LinearMap.trace ℝ Space L.toLinearMap = 0 := by
  let tr : (Space →L[ℝ] Space) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ Space).comp (ContinuousLinearMap.coeLM ℝ)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tr.continuous_of_finiteDimensional.tendsto L).comp lim) tendsto_const_nhds trace

/-- The same extraction applies at a singular direction of a previously
obtained homogeneous field. Only local derivative identities are needed. -/
theorem exists_principal (hf : AnalyticAt ℝ f x) (zero : f x = 0)
    (hne : ∃ᶠ y in 𝓝 x, f y ≠ 0)
    (symm : ∀ᶠ y in 𝓝 x, ∀ u v, inner ℝ (fderiv ℝ f y u) v = inner ℝ u (fderiv ℝ f y v))
    (trace : ∀ᶠ y in 𝓝 x, LinearMap.trace ℝ Space (fderiv ℝ f y).toLinearMap = 0) :
    ∃ H k, Principal f x H k := by
  classical
  obtain ⟨p, r, hp⟩ := hf
  have h : ∃ j, term p j ≠ 0 := by
    by_contra! hz
    obtain ⟨y, hy, hs⟩ := (hne.and_eventually hp.eventually_hasSum_sub).exists
    apply hy
    apply hs.unique
    change HasSum (fun j => term p j (y - x)) 0
    simpa only [hz, Pi.zero_apply] using (hasSum_zero (α := Space) (β := ℕ))
  have htop := Nat.find_spec h
  have hprev : ∀ j < Nat.find h, term p j = 0 :=
    fun j hj => not_ne_iff.mp (Nat.find_min h hj)
  generalize Nat.find h = m at htop hprev
  rcases m with _ | k
  · exfalso
    apply htop
    funext y
    exact (hp.coeff_zero _).trans zero
  have deriv (y : Space) :
      Tendsto (fun t : ℝ => (t ^ k)⁻¹ • fderiv ℝ f (x + t • y)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (term p (k+1)) y)) := by
    rw [term_deriv]
    apply radial hp.fderiv.hasFPowerSeriesAt _ y
    intro j hj
    rw [← term_deriv, hprev _ (Nat.succ_lt_succ hj)]
    exact fderiv_zero
  have ray (y : Space) : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds (x := y)))
  refine ⟨term p (k+1), k+1, Nat.succ_pos _, term_analytic _ _, term_smul _ _, ?_, ?_,
    Function.ne_iff.mp htop, error hp.hasFPowerSeriesAt hprev, deriv⟩
  · intro y
    apply symm_limit (deriv y)
    filter_upwards [(ray y).eventually symm] with t ht
    intro u v
    rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, ht]
  · intro y
    apply trace_limit (deriv y)
    filter_upwards [(ray y).eventually trace] with t ht
    change LinearMap.trace ℝ Space ((t ^ k)⁻¹ • (fderiv ℝ f (x + t • y)).toLinearMap) = 0
    rw [map_smul, ht, smul_zero]

end
end Max.Hypotheses.PolyMax
