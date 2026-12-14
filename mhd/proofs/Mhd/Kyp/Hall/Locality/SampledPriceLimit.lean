import Mhd.Kyp.Hall.Locality.SampledPrice
import Mhd.Kyp.Hall.Locality.RateLimit

/-!
# The price of a limiting bandwidth

A change of one degree disappears in the limit. The optimal scalar
margin thus controls both sides of the physical rate comparison.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Real Filter Topology Set Mhd.HallCycle

variable {M R : ℕ → ℕ} {L : ℕ → ℝ} {η C : ℝ}

private theorem rounded_limit (hη : η ∈ Icc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop)
    (hr : Tendsto (fun i => (R i:ℝ)/M i) atTop (𝓝 (bandwidth η))) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun i => bestError (M i) (R i/2+k)) atTop (𝓝 η) := by
  let D (i : ℕ) := min (R i/2+k) (M i/2)
  have hpos := hm.eventually (eventually_gt_atTop 0)
  have h : Tendsto (fun i => (min (R i) (M i):ℝ)/M i) atTop (𝓝 (bandwidth η)) := by
    have h' := hr.min (tendsto_const_nhds (x := (1:ℝ)))
    rw [min_eq_left (bandwidth_bijective.mapsTo hη).2] at h'
    refine h'.congr' ?_
    filter_upwards [hpos] with i hi
    conv_lhs => rhs; rw [← div_self (by positivity : (M i:ℝ) ≠ 0)]
    rw [min_div_div_right (by positivity)]
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp hm
  have hlo := h.sub hz
  have hup := h.add hz
  rw [sub_zero] at hlo
  rw [add_zero] at hup
  have hd : Tendsto (fun i => 2*(D i:ℝ)/M i) atTop (𝓝 (bandwidth η)) := by
    apply hlo.squeeze' hup
    · filter_upwards with i
      simp only [Function.comp_apply,← sub_div]
      refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (by positivity)
      exact_mod_cast (show min (R i) (M i) ≤ 2*D i + 2 by unfold D; omega)
    filter_upwards with i
    simp only [Function.comp_apply,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show 2*D i ≤ min (R i) (M i) + 2 by unfold D; omega)
  refine (bestError_limit hη hm (Eventually.of_forall fun i => min_le_right _ _) hd).congr ?_
  intro i
  by_cases h : R i/2+k ≤ M i/2
  · simp only [min_eq_left h]
  simp [min_eq_right (le_of_not_ge h),bestError,not_lt.mpr (le_of_not_ge h)]

theorem scaledCost_limit (hη : η ∈ Icc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => (R i:ℝ)/M i) atTop (𝓝 (bandwidth η)))
    (hl : Tendsto (fun i => L i/(M i:ℝ)^2) atTop (𝓝 C)) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun i => scaledCost (M i) (R i/2+k) (L i)) atTop
      (𝓝 ((C*π^2)^2*(1-6*η))) := by
  have e := rounded_limit hη hm hr k hk
  refine (((hl.mul ((scaled_sine_limit.comp hm).pow 2)).pow 2).mul
    (tendsto_const_nhds.sub (e.const_mul 6))).congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,scaledCost]
  field_simp

/-- The obstruction excludes witnesses directly, independently of the rate sign. -/
theorem price_exclusion (hη : η ∈ Icc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => (R i:ℝ)/M i) atTop (𝓝 (bandwidth η)))
    (hl : Tendsto (fun i => L i/(M i:ℝ)^2) atTop (𝓝 C))
    (h : 32*(C*π^2)^2*(1-6*η) < 15) :
    ∀ᶠ i in atTop, ¬∃ (_ : NeZero (2*M i)) (B : Storage (M i)),
      Radius (R i) B ∧ LiveSymm B ∧ Weak 0 (L i) B := by
  by_cases ht : η < 1/6
  · have hb : 5/7 < bandwidth η := by
      rcases hη.1.eq_or_lt with e|hp
      · rw [← e,bandwidth_zero]
        norm_num
      apply lt_of_lt_of_le _ (bandwidth_lower hp)
      rw [lt_div_iff₀ (by positivity)]
      linarith only [ht]
    rw [mul_assoc] at h
    filter_upwards [hm.eventually (eventually_ge_atTop 9),hr.eventually_const_lt hb,
      ((scaledCost_limit hη hm hr hl 1 le_rfl).const_mul 32).eventually_lt_const h] with i hi hb' he
    rintro ⟨inst,B,hB,hs,hw⟩
    apply he.not_ge
    apply (cost_necessary_high hi hs hw hB _).le
    refine hb'.le.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (show R i ≤ 2*(R i/2+1) by omega)
  have hn : 1-6*η ≤ 0 := by linarith only [ht]
  have he := (scaledCost_limit hη hm hr hl 1 le_rfl).eventually_lt_const
    (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) (by norm_num : (0:ℝ) < 25/64))
  filter_upwards [hm.eventually (eventually_ge_atTop 3),he] with i hi hu
  rintro ⟨inst,B,hB,hs,hw⟩
  linarith only [hu,cost_necessary hi hs hw hB]

/-- Below the lower threshold even weak storage eventually fails.
Above the upper threshold every positive limiting coefficient works strictly. -/
theorem price_bounds (hη : η ∈ Icc (0:ℝ) 1)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => (R i:ℝ)/M i) atTop (𝓝 (bandwidth η)))
    (hl : Tendsto (fun i => L i/(M i:ℝ)^2) atTop (𝓝 C)) :
    (64*(C*π^2)^2*(1-6*η) < 25 → ∀ᶠ i in atTop, L i ∉ localWeakRates (M i) (R i)) ∧
    (0 < C → 25 < 2*(C*π^2)^2*(1-6*η) → ∀ᶠ i in atTop, L i ∈ localStrictRates (M i) (R i)) := by
  constructor
  · intro h
    filter_upwards [price_exclusion hη hm hr hl (by linarith only [h])] with i hi
    exact fun hw => hi hw.2
  have h := hm.eventually (eventually_ge_atTop 3)
  intro hc h₂
  rw [mul_assoc] at h₂
  filter_upwards [h,hl.eventually_const_lt hc,
    ((scaledCost_limit hη hm hr hl 0 (by decide)).const_mul 2).eventually_const_lt h₂] with i hi hp he
  have hp' : 0 < L i := by
    by_contra! hu
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg hu (sq_nonneg _))
  obtain ⟨hL,inst,B,hB,hA,hS⟩ := cost_sufficient hi hp' he.le
  exact ⟨hL,inst,B,fun a b hab => hB a b (by omega),hA,hS⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
