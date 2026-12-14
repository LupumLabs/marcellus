import Mhd.Kyp.Hall.Locality.SampledBandwidth
import Mhd.Kyp.Hall.Locality.SampledBoostScalar
import Mhd.Kyp.Hall.Locality.SampledTrim

/-!
# Inverting the limiting bandwidth

Two saved degrees beat the three-site uncertainty of one grid. Trimming
therefore gives strict decrease. Chebyshev improvement in the other
direction gives a square-root modulus away from zero tolerance.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Set

variable {η ξ : ℝ}

theorem bandwidth_zero : bandwidth 0 = 1 := by simp [bandwidth]

theorem bandwidth_one : bandwidth 1 = 0 := by
  refine le_antisymm ?_ (by simpa using bandwidth_lower zero_lt_one)
  apply le_of_tendsto_of_tendsto (bandwidth_limit zero_lt_one)
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm' : 0 < m := by omega
  let v := 1+18*((1:ℝ)/m)^2
  have hv : 1 < v := lt_add_of_pos_right _ (by positivity)
  have hp : PassesAt m 0 v := passes_of_good (Harmonics.const 0 1)
    ⟨rfl,fun _ _ _ => by simpa only [abs_one]⟩
  have h := boost_at hm hp 1
  change PassesAt m 1 (v/(1+18*((↑(1:ℕ):ℝ)/m)^2)) at h
  rw [Nat.cast_one,show 1+18*((1:ℝ)/m)^2 = v from rfl,div_self (by linarith : v ≠ 0)] at h
  have hd : (degreeAt m 1:ℝ) ≤ 1 := by exact_mod_cast h.degree_le
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem bandwidth_lt_one (hη : 0 < η) : bandwidth η < 1 :=
  (bandwidth_upper hη).trans_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)

/-- Any relaxation saves a positive fraction of the bandwidth, even if
the degrees on a particular finite grid coincide. -/
theorem bandwidth_strict : StrictAntiOn bandwidth (Icc 0 1) := by
  intro η hη ξ hξ h
  rcases hη.1.eq_or_lt with hz|hp
  · subst η; rw [bandwidth_zero]; exact bandwidth_lt_one h
  have hv := h.trans_le hξ.2
  have hl : 0 < bandwidth η :=
    lt_of_lt_of_le (div_pos (by linarith) (by positivity)) (bandwidth_lower hp)
  have hu := bandwidth_lt_one hp
  obtain ⟨r,hr⟩ := exists_nat_gt (36/(ξ-η))
  rw [div_lt_iff₀ (by linarith : 0 < ξ-η)] at hr
  have hr' : 0 < (r:ℝ) := pos_of_mul_pos_left (lt_trans (by norm_num) hr) (sub_nonneg.mpr h.le)
  have he : η+36/(r:ℝ) ≤ ξ := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hr']; linarith only [hr]
  let N := 2^r*2
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((6*(N:ℝ)+1)/bandwidth η)
    (((N:ℝ)+2)/(1-bandwidth η)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hm
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) ha
  have hm₀ : 0 < m := by exact_mod_cast hm'
  rw [div_lt_iff₀ hl] at ha
  rw [div_lt_iff₀ (sub_pos.mpr hu)] at hb
  obtain ⟨hl',hu'⟩ := bandwidth_bounds hp hm₀
  rw [div_le_iff₀ hm'] at hl'
  rw [le_div_iff₀ hm'] at hu'
  have a : 3*N ≤ degreeAt m η := by
    exact_mod_cast (show 3*(N:ℝ) ≤ degreeAt m η by linarith only [ha,hu'])
  have b : 2*degreeAt m η+N ≤ m := by
    exact_mod_cast (show 2*(degreeAt m η:ℝ)+N ≤ m by linarith only [hb,hl'])
  have ht := trim_of_room (r := r) (by exact_mod_cast hr') (by decide : 0 < 2) a b
    (passes_degreeAt m hp) hv.le
  have hle := (ht.relax he).degree_le
  have hn : 0 < N := by unfold N; positivity
  have hd : (degreeAt m ξ:ℝ)+2 ≤ degreeAt m η := by
    exact_mod_cast (show degreeAt m ξ + 2 ≤ degreeAt m η by omega)
  have hx := (bandwidth_bounds (hp.trans h) hm₀).2
  rw [le_div_iff₀ hm'] at hx
  exact lt_of_mul_lt_mul_right (by linarith only [hx,hd,hl'] :
    bandwidth ξ * m < bandwidth η * m) hm'.le

/-- Quantitative control on the inverse problem from below. -/
theorem bandwidth_boost (hη : 0 ≤ η) (h : η ≤ ξ) (hξ : ξ ≤ 1) :
    η * (1+9/2*(bandwidth η-bandwidth ξ)^2) ≤ ξ := by
  rcases hη.eq_or_lt with rfl|hp
  · simpa using h
  rcases h.eq_or_lt with rfl|hlt
  · simp
  have hξ' := hp.trans hlt
  have hb := bandwidth_strict ⟨hp.le,h.trans hξ⟩ ⟨hξ'.le,hξ⟩ hlt
  have ht := ((bandwidth_limit hp).sub (bandwidth_limit hξ')).sub
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  rw [sub_zero] at ht
  have ht' := ((ht.pow 2).const_mul (9/2)).const_add 1 |>.const_mul η
  refine le_of_tendsto ht' ?_
  filter_upwards [eventually_ge_atTop 3,ht.eventually_const_lt (sub_pos.mpr hb)] with m hm hm'
  have hm₀ : 0 < m := by omega
  rw [← sub_div,← sub_div] at hm'
  have hn : 0 < 2*(degreeAt m η:ℝ)-2*degreeAt m ξ-2 :=
    by simpa using (lt_div_iff₀ (by positivity : 0 < (m:ℝ))).mp hm'
  have hd : degreeAt m ξ + 1 ≤ degreeAt m η := by
    exact_mod_cast (show (degreeAt m ξ:ℝ) + 1 ≤ degreeAt m η by linarith only [hn])
  let k := degreeAt m η - (degreeAt m ξ + 1)
  have he : 2*(degreeAt m η:ℝ)/m - 2*degreeAt m ξ/m - 2/m = 2*((k:ℝ)/m) := by
    unfold k
    rw [Nat.cast_sub hd,Nat.cast_add,Nat.cast_one]
    ring
  rw [he,show 9/2*(2*((k:ℝ)/m))^2 = 18*((k:ℝ)/m)^2 by ring]
  by_contra! hbad
  have hp' := boost_at hm (passes_degreeAt m hξ') k
  rw [mul_comm] at hbad
  have hle := (hp'.relax ((div_lt_iff₀' (by positivity)).mpr hbad).le).degree_le
  unfold k at hle
  omega

private theorem cubic (hη : 0 ≤ η) (h : η ≤ ξ) (hξ : ξ ≤ 1) :
    9 * (bandwidth η - bandwidth ξ)^3 ≤ 22 * (ξ-η) := by
  rcases h.eq_or_lt with rfl|hl
  · simp
  have hi := hη.trans_lt hl
  have htop := bandwidth_strict.antitoneOn (show η ∈ Icc (0:ℝ) 1 from ⟨hη,h.trans hξ⟩)
    (show ξ ∈ Icc (0:ℝ) 1 from ⟨hi.le,hξ⟩) h
  have hu : bandwidth η ≤ 1 := by
    rcases hη.eq_or_lt with rfl|hp
    · exact bandwidth_zero.le
    exact (bandwidth_lt_one hp).le
  have hb := bandwidth_lower hi
  rw [div_le_iff₀ (by positivity)] at hb
  have hn : 0 ≤ bandwidth ξ := nonneg_of_mul_nonneg_left (by linarith only [hξ,hb])
    (by positivity : 0 < 1+ξ)
  let g := bandwidth η - bandwidth ξ
  have hg : g ≤ 2*ξ := by
    unfold g
    linarith only [hu,hb,mul_le_mul_of_nonneg_right (htop.trans hu) hi.le]
  have hs : g^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr htop)
      (show g ≤ 1 by unfold g; linarith only [hu,hn]) 2
  change 9*g^3 ≤ _
  have hx : η*(1+9/2*g^2) ≤ ξ := bandwidth_boost hη h hξ
  linarith only [hx,mul_le_mul_of_nonneg_right hg (sq_nonneg g),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)]

/-- Global Hölder control, including the zero-tolerance endpoint. -/
theorem bandwidth_modulus (hη : η ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    9 * |bandwidth η - bandwidth ξ|^3 ≤ 22 * |η-ξ| := by
  rcases le_total η ξ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (bandwidth_strict.antitoneOn hη hξ h)),abs_sub_comm η,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact cubic hη.1 h hξ.2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (bandwidth_strict.antitoneOn hξ hη h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact cubic hξ.1 h hη.2

theorem bandwidth_continuous : ContinuousOn bandwidth (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro η hη ε hε
  refine ⟨9*ε^3/22,by positivity,?_⟩
  intro ξ hξ h
  rw [Real.dist_eq] at h ⊢
  apply (pow_lt_pow_iff_left₀ (abs_nonneg _) hε.le (by decide : 3 ≠ 0)).mp
  linarith only [bandwidth_modulus hξ hη,h]

theorem bandwidth_bijective : BijOn bandwidth (Icc 0 1) (Icc 0 1) := by
  refine ⟨?_,bandwidth_strict.injOn,?_⟩
  · intro x hx
    have h := bandwidth_strict.antitoneOn
    simpa [bandwidth_zero,bandwidth_one] using
      And.intro (h hx (right_mem_Icc.mpr zero_le_one) hx.2)
        (h (left_mem_Icc.mpr zero_le_one) hx hx.1)
  simpa [SurjOn,bandwidth_zero,bandwidth_one] using
    intermediate_value_Icc' zero_le_one bandwidth_continuous

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
