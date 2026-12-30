import Max.Hypotheses.PolyMax.Splitting.LeadingSeries

/-! # Joint limits from radial limits of analytic fields

The radial limit identifies the first possible Taylor coefficient.
Its uniform remainder then permits moving directions and signed radii.
Applied to a derivative, this gives the local control needed by the
implicit branch argument.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Filter Topology Leading Asymptotics

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f G : Space → V} {x : Space} {k : ℕ}

private theorem before {p : FormalMultilinearSeries ℝ Space V} (an : HasFPowerSeriesAt f p x)
    (rays : ∀ u, Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • u)) (𝓝[>] 0) (𝓝 (G u))) :
    ∀ j < k, term p j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    funext u
    have lim := radial an (fun i hi => ih i hi (hi.trans hj)) u
    have ht : Tendsto (fun t : ℝ => t^(k-j)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_pos_of_lt hj).ne'] using!
        ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (k-j))
    have zero := ht.smul (rays u)
    rw [zero_smul] at zero
    apply tendsto_nhds_unique_of_eventuallyEq lim zero
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [smul_smul,pow_sub₀ _ ht.ne' hj.le]
    congr 1
    field_simp

theorem joint {α : Type*} {l : Filter α} {s : α → ℝ} {u : α → Space} {v : Space}
    (an : AnalyticAt ℝ f x)
    (rays : ∀ y, Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • y)) (𝓝[>] 0) (𝓝 (G y)))
    (hs : Tendsto s l (𝓝[≠] 0)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (s i ^ k)⁻¹ • f (x + s i • u i)) l (𝓝 (G v)) := by
  obtain ⟨p,_,hp⟩ := an
  have zero := before hp.hasFPowerSeriesAt rays
  rw [tendsto_nhds_unique (rays v) (radial hp.hasFPowerSeriesAt zero v)]
  have h0 : Tendsto (fun i => s i • u i) l (𝓝 0) := by
    simpa using (hs.mono_right nhdsWithin_le_nhds).smul hu
  have grow : (fun i => ‖s i • u i‖ ^ k) =O[l] fun i => s i ^ k := by
    have e := (isBigO_refl (fun i => s i ^ k) l).norm_left.mul
      ((hu.norm.pow k).isBigO_one ℝ)
    simpa only [norm_smul, mul_pow, norm_pow, mul_one] using e
  have err := ((error hp.hasFPowerSeriesAt zero).comp_tendsto h0).trans_isBigO grow
  have lim := err.tendsto_inv_smul_nhds_zero.add ((term_analytic p k v).continuousAt.tendsto.comp hu)
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [hs.eventually self_mem_nhdsWithin] with i hi
  simp [term_smul, smul_sub, inv_smul_smul₀ (pow_ne_zero k (show s i ≠ 0 from hi))]

end Max.Hypotheses.PolyMax.PlaneTarget
