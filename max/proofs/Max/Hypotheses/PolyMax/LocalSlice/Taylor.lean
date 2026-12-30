import Max.Hypotheses.PolyMax.LocalSlice.Expansion

/-! # The leading Taylor term and a summable majorant -/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Filter Topology Asymptotics

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x : Space} {k : ℕ} {p : Series}

private theorem rescale (h : Principal f x H k) (y : Space) :
    Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f (x + t • y)) (𝓝[>] 0) (𝓝 (H y)) := by
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ))
      (𝓝 0)).smul (tendsto_const_nhds (x := y)))
  have scale : (fun t : ℝ => ‖t • y‖ ^ k) =O[𝓝[>] 0] (fun t => t ^ k) := by
    simpa only [norm_smul, mul_pow, ← norm_pow, mul_comm] using
      (isBigO_norm_left.mpr (isBigO_refl (fun t : ℝ => t ^ k) (𝓝[>] 0))).const_mul_left (‖y‖ ^ k)
  have e := (h.error.comp_tendsto ht).trans_isBigO scale
  have lim := e.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := H y))
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp [h.hom, smul_sub, inv_smul_smul₀ (pow_ne_zero k ht.ne')]

theorem terms (h : Principal f x H k) (hp : HasFPowerSeriesAt f p x) :
    (∀ j < k, Leading.term p j = 0) ∧ Leading.term p k = H := by
  have zero : ∀ j < k, Leading.term p j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      funext y
      have r := Leading.radial hp (fun i hi => ih i hi (hi.trans hj)) y
      have hz : Tendsto (fun t : ℝ => t ^ (k - j)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hj)] using
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (k-j)
      have hs := hz.smul (rescale h y)
      rw [zero_smul] at hs
      apply tendsto_nhds_unique_of_eventuallyEq r hs
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [smul_smul, pow_sub₀ _ ht.ne' hj.le]
      field_simp
  exact ⟨zero, funext fun y => tendsto_nhds_unique (Leading.radial hp zero y) (rescale h y)⟩

theorem majorant (hp : HasFPowerSeriesAt f p x) {B : ℝ} (pos : 0 < B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Summable (fun n => ‖p n‖ * B ^ n * ρ ^ n) := by
  obtain ⟨s, hs, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have s₀ : 0 < (s : ℝ) := ENNReal.coe_pos.mp hs
  let ρ := min 1 ((s : ℝ) / B)
  have hr : 0 < ρ := lt_min one_pos (div_pos s₀ pos)
  have le : B * ρ ≤ s := by rw [mul_comm]; exact (le_div_iff₀ pos).mp (min_le_right _ _)
  let r : NNReal := ⟨B * ρ, (mul_pos pos hr).le⟩
  have small : r ≤ s := le
  have sum := p.summable_norm_mul_pow ((ENNReal.coe_le_coe.mpr small).trans_lt lt)
  change Summable (fun n => ‖p n‖ * (B * ρ) ^ n) at sum
  exact ⟨ρ, hr, min_le_left _ _, by simpa only [mul_pow, mul_assoc] using sum⟩

end
end Max.Hypotheses.PolyMax.LocalSlice
