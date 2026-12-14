import Mhd.Kyp.Hall.Locality.SampledDenseComparison

/-!
# A linear law at full bandwidth

The normalized missing bandwidth has a limit. Each interior tolerance
bounds the same coefficient from both sides, with relative uncertainty
tending to zero. No limiting space of entire functions is required.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Set Filter Topology Dense

/-- Magnitude of the right derivative of bandwidth at zero tolerance. -/
def denseSlope := sSup ((fun η => bandwidth η * denseScale η) '' Ioo (0:ℝ) 1)

theorem denseSlope_bracket {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) :
    bandwidth η * denseScale η ≤ denseSlope ∧ denseSlope * bandwidth η ≤ denseScale η := by
  let S := (fun ξ => bandwidth ξ * denseScale ξ) '' Ioo (0:ℝ) 1
  have he : bandwidth η * denseScale η ∈ S := ⟨η,hη,rfl⟩
  have hu : ∀ a ∈ S, a ≤ denseScale η / bandwidth η := by
    rintro _ ⟨ξ,hξ,rfl⟩
    rw [le_div_iff₀ (inside hη).1,mul_right_comm]
    have hm : bandwidth ξ * bandwidth η ≤ min (bandwidth ξ) (bandwidth η) := by
      exact le_min (mul_le_of_le_one_right (inside hξ).1.le (inside hη).2.le)
        (mul_le_of_le_one_left (inside hη).1.le (inside hξ).2.le)
    exact (mul_le_mul_of_nonneg_right hm (zero_le_one.trans (denseScale_bounds hξ.1).1)).trans
      (denseScale_compare hξ hη)
  exact ⟨le_csSup ⟨_,hu⟩ he,(le_div_iff₀ (inside hη).1).mp (csSup_le ⟨_,he⟩ hu)⟩

private theorem bandwidth_right : Tendsto bandwidth (𝓝[>] 0) (𝓝 1) := by
  have h := bandwidth_continuous 0 (left_mem_Icc.mpr zero_le_one)
  rw [ContinuousWithinAt,bandwidth_zero] at h
  exact h.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)))

theorem denseScale_limit : Tendsto denseScale (𝓝[>] 0) (𝓝 denseSlope) := by
  have hb := bandwidth_right
  have lo := hb.const_mul denseSlope
  have hi := tendsto_const_nhds (x := denseSlope) |>.div hb one_ne_zero
  rw [mul_one] at lo
  rw [div_one] at hi
  apply lo.squeeze' hi
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    exact (denseSlope_bracket hη).2
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  change denseScale η ≤ denseSlope / bandwidth η
  rw [le_div_iff₀ (inside hη).1,mul_comm]
  exact (denseSlope_bracket hη).1

theorem denseSlope_mem : denseSlope ∈ Icc (1:ℝ) 2 :=
  isClosed_Icc.mem_of_tendsto denseScale_limit
    (eventually_mem_nhdsWithin.mono fun _ h => denseScale_bounds h)

theorem bandwidth_endpoint_linear :
    Tendsto (fun η => (1-bandwidth η)/η) (𝓝[>] 0) (𝓝 denseSlope) := by
  have h : Tendsto (fun η : ℝ => 1+η) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (show Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0)
      from tendsto_id.mono_left nhdsWithin_le_nhds).const_add 1
  have e := denseScale_limit.div h one_ne_zero
  rw [div_one] at e
  refine e.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  have hp := hη.1
  change denseScale η / (1+η) = (1-bandwidth η)/η
  unfold denseScale
  field_simp
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
