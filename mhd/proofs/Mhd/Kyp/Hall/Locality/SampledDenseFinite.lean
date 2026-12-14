import Mhd.Kyp.Hall.Locality.SampledDenseLimit

/-!
# Finite bounds for the slope at zero tolerance

The one-site uncertainty in the inverse problem becomes small relative
to the missing bandwidth when the number of missing sites grows.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Set

theorem denseSlope_finite {m d : ℕ} (hd : 0 < d) (hu : d < m/2) :
    (2*(d:ℝ)/m)*((1-(2*(d:ℝ)+1)/m)*(1+minimumMass m d)) ≤ denseSlope ∧
    denseSlope*(2*(d:ℝ)/m) ≤ (1-2*(d:ℝ)/m)*(1+minimumMass m d) := by
  have hm : 0 < m := by omega
  obtain ⟨hl,hr⟩ := bestError_bracket hm hu.le
  have hp : 0 < minimumMass m d := zero_lt_one.trans_le (minimumMass_spec hu).2.2.1
  have he : bestError m d ∈ Ioo (0:ℝ) 1 := by
    refine ⟨by rw [bestError,if_pos hu]; positivity,lt_of_le_of_ne (bestError_mem m d).2 ?_⟩
    intro h
    rw [h,bandwidth_one] at hl
    exact (show 0 < 2*(d:ℝ)/m by positivity).not_ge hl
  have hs := denseSlope_bracket he
  have e : denseScale (bestError m d) = (1-bandwidth (bestError m d))*(1+minimumMass m d) := by
    rw [denseScale,bestError,if_pos hu,inv_inv]
  rw [e] at hs
  have ha : 0 ≤ 1+minimumMass m d := by positivity
  have hb := (Dense.inside he).2
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hr _) ha) (by positivity))
      ((mul_le_mul_of_nonneg_right hl (mul_nonneg (sub_nonneg.mpr hb.le) ha)).trans hs.1),
    (mul_le_mul_of_nonneg_left hl (zero_le_one.trans denseSlope_mem.1)).trans
      (hs.2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) ha))⟩

variable {M D : ℕ → ℕ}

/-- The site uncertainty is negligible even for a sublinear gap,
provided that the gap itself tends to infinity. -/
theorem bestError_dense_limit
    (hg : Tendsto (fun i => M i - 2*D i) atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 1)) :
    Tendsto (fun i => (1-2*(D i:ℝ)/M i) / bestError (M i) (D i)) atTop (𝓝 denseSlope) := by
  have hm := tendsto_atTop_mono (fun i => Nat.sub_le (M i) (2*D i)) hg
  have hd : ∀ᶠ i in atTop, D i < M i/2 := by
    filter_upwards [hg.eventually (eventually_ge_atTop 2)] with i hi
    omega
  have he : Tendsto (fun i => bestError (M i) (D i)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨bestError_limit (left_mem_Icc.mpr zero_le_one)
      hm (hd.mono fun _ h => h.le) (by rwa [bandwidth_zero]),?_⟩
    filter_upwards [hd] with i hi
    have := (minimumMass_spec hi).2.2.1
    simp only [mem_Ioi,bestError,if_pos hi]
    positivity
  have hq : Tendsto (fun i => (1-bandwidth (bestError (M i) (D i)))/(1-2*(D i:ℝ)/M i))
      atTop (𝓝 1) := by
    have hl := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hg).const_sub 1
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hl tendsto_const_nhds ?_ ?_ <;> filter_upwards [hd] with i hi <;>
      have h : 2*D i < M i := by omega
    all_goals
      have hp : 0 < M i := by omega
      have hx : 2*(D i:ℝ) < M i := by exact_mod_cast h
      have hz : 0 < 1-2*(D i:ℝ)/M i :=
        sub_pos.mpr ((div_lt_one (by positivity)).mpr hx)
      obtain ⟨ha,hb⟩ := bestError_bracket hp hi.le
    · rw [le_div_iff₀ hz]
      refine le_trans (le_of_eq ?_) (sub_le_sub_left hb 1)
      simp only [Function.comp_apply,Nat.cast_sub h.le,Nat.cast_mul,Nat.cast_ofNat]
      have := sub_pos.mpr hx
      field_simp
      ring
    rw [div_le_iff₀ hz,one_mul]
    exact sub_le_sub_left ha _
  have h := (bandwidth_endpoint_linear.comp he).div hq one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hne : 1-bandwidth (bestError (M i) (D i)) ≠ 0 := by
    intro h
    simp [h] at hi
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
