import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualPoly

/-! # The support maximum occurs on the marked boundary

On the compact triangle with t ≥ 0 and r t ≤ v ≤ 1, a maximum of E
with r t < v would require a nonnegative v derivative and a nonpositive
t derivative. The differential alternative excludes this except at (1,1).
At that corner stationarity fixes the weight and a direct comparison
gives a strictly larger value elsewhere.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMax

open RidgeRayDualPoly Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {r a t v : ℝ}

/-- The compact region of source parameters used for the support test. -/
def triangle (r : ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ r * z.1 ≤ z.2 ∧ z.2 ≤ 1}

theorem compact (hr : 0 < r) : IsCompact (triangle r) := by
  have closed : IsClosed (triangle r) := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_const.mul continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc (a := (0,0)) (b := ((1 / r, 1) : ℝ × ℝ))).of_isClosed_subset closed
  intro z hz
  exact ⟨⟨hz.1,(mul_nonneg hr.le hz.1).trans hz.2.1⟩,
    ⟨(le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hz.2.1.trans hz.2.2),hz.2.2⟩⟩

private theorem right {g : ℝ → ℝ} {m : ℝ} (d : HasDerivAt g m t)
    (h : ∀ᶠ s in 𝓝[>] t, g s ≤ g t) : m ≤ 0 := by
  have sub : Ioi t ⊆ {t}ᶜ := fun _ h => ne_of_gt h
  apply le_of_tendsto (d.tendsto_slope.mono_left (nhdsWithin_mono _ sub))
  filter_upwards [h,self_mem_nhdsWithin] with s hs ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr (le_of_lt ht))

private theorem left {g : ℝ → ℝ} {m : ℝ} (d : HasDerivAt g m t)
    (h : ∀ᶠ s in 𝓝[<] t, g s ≤ g t) : 0 ≤ m := by
  have sub : Iio t ⊆ {t}ᶜ := fun _ h => ne_of_lt h
  apply ge_of_tendsto (d.tendsto_slope.mono_left (nhdsWithin_mono _ sub))
  filter_upwards [h,self_mem_nhdsWithin] with s hs ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hs) (sub_nonpos.mpr (le_of_lt ht))

private theorem corner (hr : 0 < r) (hr' : r < 1) :
    ∃ w ∈ triangle r, E (1 / 2) 1 1 < E (1 / 2) w.1 w.2 := by
  let z := (1 - r) / 2
  have hz : 0 < z := by unfold z; linarith
  have small : z < 1 := by unfold z; linarith
  refine ⟨(1 + z,1 - z),⟨by change 0 ≤ 1 + z; positivity,?_,by change 1 - z ≤ 1; linarith⟩,?_⟩
  · change r * (1 + z) ≤ 1 - z
    unfold z
    nlinarith [sq_nonneg (1 - r)]
  change E (1 / 2) 1 1 < E (1 / 2) (1 + z) (1 - z)
  have bound : (1 - z) ^ 2 * (1 + z) ^ 3 ≤ 1 + z := by
    rw [show (1 - z) ^ 2 * (1 + z) ^ 3 = (1 - z ^ 2) ^ 2 * (1 + z) by ring]
    have h0 : 0 ≤ 1 - z ^ 2 := by nlinarith
    exact mul_le_of_le_one_left (by positivity) (by nlinarith [mul_nonneg (sq_nonneg z) h0])
  have slack : 0 < z / 2 - 1 + 2 / (1 + z + 1) := by
    field_simp
    nlinarith [sq_pos_of_pos hz]
  unfold E f
  linear_combination slack + 3 / 2 * bound

private theorem boundary (ha : 0 < a) (hr : 0 < r) (hr' : r < 1)
    (mem : (t,v) ∈ triangle r)
    (best : ∀ w ∈ triangle r, E a w.1 w.2 ≤ E a t v) : v = r * t := by
  obtain ⟨ht,le,hv⟩ : 0 ≤ t ∧ r * t ≤ v ∧ v ≤ 1 := mem
  apply le.antisymm'
  by_contra! lt
  have vp := lt_of_le_of_lt (mul_nonneg hr.le ht) lt
  have stays : ∀ᶠ u in 𝓝 t, r * u < v :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds lt)
  have dn : horizontal a t v ≤ 0 := by
    apply right (hh a v ht)
    filter_upwards [self_mem_nhdsWithin,stays.filter_mono nhdsWithin_le_nhds] with u hu lo
    exact best (u,v) ⟨ht.trans (le_of_lt hu),lo.le,hv⟩
  have tp : 0 < t := by
    refine ht.lt_of_ne fun eq => ?_
    rw [← eq] at dn
    simp [horizontal,f,df] at dn
    linarith
  have up : 0 ≤ vertical a t v := by
    apply left (RidgeRayDualPoly.hv a t v)
    have lo : ∀ᶠ z in 𝓝 v, r * t < z := lt_mem_nhds lt
    filter_upwards [self_mem_nhdsWithin,lo.filter_mono nhdsWithin_le_nhds] with z hz ge
    exact best (t,z) ⟨ht,ge.le,(le_of_lt hz).trans hv⟩
  by_cases eq : (t,v) = (1,1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have stationary : IsLocalMax (fun u => E a u 1) 1 := by
      filter_upwards [stays,lt_mem_nhds tp] with u hu pos
      exact best (u,1) ⟨pos.le,hu.le,le_rfl⟩
    have zero := stationary.hasDerivAt_eq_zero (hh a 1 ht)
    have half : a = 1 / 2 := by
      norm_num [horizontal,f,df] at zero
      linarith
    obtain ⟨w,hw,higher⟩ := corner hr hr'
    rw [half] at best
    exact higher.not_ge (best w hw)
  exact (rise ha tp vp hv eq up).not_ge dn

/-- It suffices to maximize the single-variable support with v = r t. -/
theorem reduce (ha : 0 < a) (hr : 0 < r) (hr' : r < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ w ∈ triangle r, E a w.1 w.2 ≤ E a t (r * t) := by
  have ne : (triangle r).Nonempty := ⟨(0,0),by simp [triangle]⟩
  have cont : ContinuousOn (fun w : ℝ × ℝ => E a w.1 w.2) (triangle r) := by
    intro w hw
    have ht := hw.1
    apply ContinuousAt.continuousWithinAt
    unfold E f
    fun_prop (disch := positivity)
  obtain ⟨⟨t,v⟩,mem,best⟩ := (compact hr).exists_isMaxOn ne cont
  have all : ∀ w ∈ triangle r, E a w.1 w.2 ≤ E a t v := fun _ hw => best hw
  exact ⟨t,mem.1,(boundary ha hr hr' mem all) ▸ all⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMax
