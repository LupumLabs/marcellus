import Mhd.Kyp.Hall.Locality.SampledResonance

/-!
# Sharp square-root law at the unit tolerance endpoint

Reciprocal bandwidths have asymptotically unit ratio. Monotonicity
therefore transfers their exact quadratic error law to all tolerances.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Real Set Topology

private def level (q : ℕ) := (1 + π/q*tan (π/q/2))⁻¹

private theorem level_mem {q : ℕ} (hq : 2 ≤ q) : level q ∈ Icc (0:ℝ) 1 := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := zero_lt_one.trans hq'
  have ha := div_lt_self pi_pos hq'
  have h := tan_pos_of_pos_of_lt_pi_div_two (show 0 < π/q/2 by positivity) (by linarith)
  exact ⟨by unfold level; positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

private theorem level_limit :
    Tendsto (fun q : ℕ => (q:ℝ)^2 * (1 - level q)) atTop (𝓝 (π^2/2)) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat π).div_const 2
  rw [zero_div] at ht
  have hc := (continuous_cos.tendsto 0).comp ht
  have hs := (continuous_sinc.tendsto 0).comp ht
  have hx := (hs.div hc (by simp)).const_mul (π^2/2)
  simp only [sinc_zero,cos_zero,div_one,mul_one] at hx
  have hy := (hx.div_atTop ((tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).const_add 1
  rw [add_zero] at hy
  have h := hx.div hy one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := zero_lt_one.trans hq'
  have ht' := tan_pos_of_pos_of_lt_pi_div_two (show 0 < π/q/2 by positivity)
    (by linarith [div_lt_self pi_pos hq'])
  have he : π^2/2 * (sinc (π/q/2) / cos (π/q/2)) = (q:ℝ)^2 * (π/q*tan (π/q/2)) := by
    rw [sinc_of_ne_zero (by positivity),tan_eq_sin_div_cos]
    field_simp
  simp only [Pi.div_apply,Function.comp_apply,he,level]
  rw [mul_div_cancel_left₀ _ (by positivity : (q:ℝ)^2 ≠ 0)]
  have ht₀ : 0 < π/q*tan (π/q/2) := by positivity
  generalize π/q*tan (π/q/2) = x at ht₀ ⊢
  field_simp
  ring

private theorem left_mem : ∀ᶠ η : ℝ in 𝓝[<] 1, η ∈ Ico 0 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with η hu hl
  exact ⟨le_of_lt hl,hu⟩

private theorem left_pos {η : ℝ} (hη : η ∈ Ico (0:ℝ) 1) : 0 < bandwidth η := by
  rw [← bandwidth_one]
  exact bandwidth_strict (Ico_subset_Icc_self hη) (right_mem_Icc.mpr zero_le_one) hη.2

private theorem left_limit : Tendsto bandwidth (𝓝[<] 1) (𝓝[>] 0) := by
  have h : Tendsto (fun η : ℝ => η) (𝓝[<] 1) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
      left_mem.mono (fun _ hη => Ico_subset_Icc_self hη)⟩
  have ht := (bandwidth_continuous 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h
  rw [bandwidth_one] at ht
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,left_mem.mono fun _ hη => left_pos hη⟩

private theorem squeeze_level {Q : ℝ → ℕ} (hq : Tendsto Q (𝓝[<] 1) atTop)
    (hp : Tendsto (fun η => (Q η:ℝ)*bandwidth η) (𝓝[<] 1) (𝓝 1)) :
    Tendsto (fun η => (1 - level (Q η))/bandwidth η^2) (𝓝[<] 1) (𝓝 (π^2/2)) := by
  have h := (level_limit.comp hq).div (hp.pow 2) (by norm_num)
  rw [one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0),left_mem] with η hn hη
  simp only [Pi.div_apply,Function.comp_apply,mul_pow]
  exact mul_div_mul_left _ _ (by positivity : (Q η:ℝ)^2 ≠ 0)

/-- The exact quadratic coefficient for the error deficit at small
bandwidth, with no restriction to a sequence of rational bandwidths. -/
theorem bandwidth_endpoint_quadratic :
    Tendsto (fun η => (1-η)/bandwidth η^2) (𝓝[<] 1) (𝓝 (π^2/2)) := by
  let Q (η : ℝ) := ⌊(bandwidth η)⁻¹⌋₊
  have hi := tendsto_inv_nhdsGT_zero.comp left_limit
  have hq : Tendsto Q (𝓝[<] 1) atTop := tendsto_nat_floor_atTop.comp hi
  have hp : Tendsto (fun η => (Q η:ℝ)*bandwidth η) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Function.comp_def,div_inv_eq_mul,Q] using tendsto_nat_floor_div_atTop.comp hi
  have hs : Tendsto (fun η => Q η + 1) (𝓝[<] 1) atTop :=
    (tendsto_add_atTop_nat 1).comp hq
  have hp' : Tendsto (fun η => (↑(Q η+1:ℕ):ℝ)*bandwidth η) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Nat.cast_add_one,add_mul,one_mul,add_zero] using
      hp.add (tendsto_nhdsWithin_iff.mp left_limit).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (squeeze_level hs hp')
    (squeeze_level hq hp) ?_ ?_
  · filter_upwards [left_mem,hq.eventually (eventually_ge_atTop 2)] with η hη hn
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sub_le_sub_left
    have hn' : 2 ≤ Q η + 1 := by omega
    apply (bandwidth_strict.le_iff_ge (level_mem hn') (Ico_subset_Icc_self hη)).mp
    rw [level,bandwidth_resonance hn',Nat.cast_add_one]
    have h := one_div_le_one_div_of_le (inv_pos.mpr (left_pos hη))
      (Nat.lt_floor_add_one (bandwidth η)⁻¹).le
    simpa only [one_div,inv_inv,Q] using h
  filter_upwards [left_mem,hq.eventually (eventually_ge_atTop 2)] with η hη hn
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_left
  apply (bandwidth_strict.le_iff_ge (Ico_subset_Icc_self hη) (level_mem hn)).mp
  rw [level,bandwidth_resonance hn]
  have h := one_div_le_one_div_of_le (show 0 < (Q η:ℝ) by positivity)
    (Nat.floor_le (inv_pos.mpr (left_pos hη)).le)
  simpa only [one_div,inv_inv] using h

/-- The sharp leading constant for bandwidth as η increases to one. -/
theorem bandwidth_endpoint_sqrt :
    Tendsto (fun η => bandwidth η / √(1-η)) (𝓝[<] 1) (𝓝 (√2/π)) := by
  have h := bandwidth_endpoint_quadratic.sqrt.inv₀ (by positivity)
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq pi_pos.le,inv_div] at h
  refine h.congr' ?_
  filter_upwards [left_mem] with η hη
  rw [Real.sqrt_div (sub_nonneg.mpr hη.2.le),Real.sqrt_sq (left_pos hη).le,inv_div]

/-- The same coefficient holds on finite grids as soon as the degree
grows unboundedly but its fraction of the grid tends to zero.
No divisibility hypothesis relates the degree to the grid size. -/
theorem bestError_sparse_limit {M D : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    (hd : Tendsto D atTop atTop)
    (ht : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 0)) :
    Tendsto (fun i => (1-bestError (M i) (D i))/(2*(D i:ℝ)/M i)^2)
      atTop (𝓝 (π^2/2)) := by
  let x (i : ℕ) := 2*(D i:ℝ)/M i
  let e (i : ℕ) := bestError (M i) (D i)
  have hr : ∀ᶠ i in atTop, D i ≤ M i/2 := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      ht.eventually_lt_const zero_lt_one] with i hi h
    rw [div_lt_iff₀ (by positivity),one_mul] at h
    have : 2*D i < M i := by exact_mod_cast h
    omega
  have hb : ∀ᶠ i in atTop, 0 < x i ∧ x i ≤ bandwidth (e i) ∧
      bandwidth (e i) ≤ (2*(D i:ℝ)+1)/M i := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_gt_atTop 0),hr] with i hi hj h
    exact ⟨by unfold x; positivity,bestError_bracket hi h⟩
  have he : Tendsto e atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨bestError_limit (right_mem_Icc.mpr zero_le_one)
      hm hr (by rw [bandwidth_one]; exact ht),?_⟩
    filter_upwards [hb] with i h
    apply (bandwidth_strict.lt_iff_gt (right_mem_Icc.mpr zero_le_one)
      (bestError_mem (M i) (D i))).mp
    rw [bandwidth_one]
    exact h.1.trans_le h.2.1
  have ht' : Tendsto (fun i => bandwidth (e i)/x i) atTop (𝓝 1) := by
    have hu := ((tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp hd).const_add 1
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hb] with i h
      exact (one_le_div h.1).mpr h.2.1
    filter_upwards [hb,hm.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_gt_atTop 0)] with i h hi hj
    refine (div_le_div_of_nonneg_right h.2.2 h.1.le).trans_eq ?_
    simp only [Function.comp_apply,x]
    field_simp
  have h := (bandwidth_endpoint_quadratic.comp he).mul (ht'.pow 2)
  rw [one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hb] with i hi
  have hp : 0 < bandwidth (e i) := hi.1.trans_le hi.2.1
  change (1 - e i)/bandwidth (e i)^2 * (bandwidth (e i) / x i)^2 = (1-e i)/x i^2
  rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (by positivity : bandwidth (e i)^2 ≠ 0)]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
