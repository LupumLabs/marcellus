import Mhd.Kyp.Hall.Locality.SampledInverse

/-!
# Transporting a critical margin through rounding

A continuous monotone bound can be tested along any unbounded sequence of
grids tending to infinity. One may discard a sublinear initial block of
degrees and allow an additive error tending to zero. No differentiability
or uniqueness of a minimizing rule is needed.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled

noncomputable section
open Filter Topology Set

namespace Exchange

/-- Bandwidth increment for d minus the first strict degree, in sites.
The correction is +3 for upper bounds and -1 for lower bounds. -/
def shift (m d : ℕ) (c : ℝ) := (2*((d:ℝ)-scalarDegree m)+c)/m

theorem pass_iff (m d : ℕ) : scalarDegree m ≤ d ↔ bestError m d < 1/6 := by
  rw [degree_le_iff,← Mhd.Kyp.Hall.Locality.CosineExchange.strict_sixth_iff]
  exact passes_iff_error (by norm_num)

theorem bracket {m d : ℕ} (hm : 0 < m) (hd : d ≤ m/2) :
    shift m d (-1) < bandwidth (bestError m d) - fraction ∧
    bandwidth (bestError m d) - fraction ≤ shift m d 3 := by
  have hp : 0 < (m:ℝ) := by positivity
  have hD := (pass_iff m (scalarDegree m)).mp le_rfl
  have ht := bandwidth_strict (bestError_mem _ _) (by norm_num : (1/6:ℝ) ∈ Icc 0 1) hD
  rw [bandwidth_sixth] at ht
  have hu := ht.trans_le (bestError_bracket hm ((pass_iff _ _).mpr
    ((passes_iff_error (by norm_num)).mp (full_degree m)))).2
  obtain ⟨a,b⟩ := bestError_bracket hm hd
  have hl := (fraction_bounds hm).1
  unfold shift
  constructor
  · exact lt_of_eq_of_lt (by ring)
      ((sub_le_sub_right a _).trans_lt (sub_lt_sub_left hu _))
  refine (sub_le_sub b hl).trans_eq ?_
  ring

/-- First passage has positive slack even at zero extra degrees. -/
theorem no_unshifted_upper (m : ℕ) (L : ℝ) :
    L * shift m (scalarDegree m) 0 < 1-6*bestError m (scalarDegree m) := by
  simp only [shift,sub_self,mul_zero,add_zero,zero_div]
  linarith only [(pass_iff m _).mp (le_refl (scalarDegree m))]

private def atBandwidth (η : ℝ) (m : ℕ) := ⌊bandwidth η / 2 * m⌋₊

private theorem fits {η : ℝ} (hη : η ∈ Icc (0:ℝ) 1) (m : ℕ) :
    atBandwidth η m ≤ m/2 := by
  have hb := bandwidth_bijective.mapsTo hη
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have h := Nat.floor_le (show 0 ≤ bandwidth η / 2 * m by
    have := hb.1
    positivity)
  change (atBandwidth η m:ℝ) ≤ _ at h
  have hu : (atBandwidth η m:ℝ)*2 ≤ m := by
    linarith only [h,mul_le_mul_of_nonneg_right hb.2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact_mod_cast hu

variable {M K : ℕ → ℕ} {η : ℝ}

private theorem approach (hη : η ∈ Icc (0:ℝ) 1) (hm : Tendsto M atTop atTop) :
    Tendsto (fun i => 2*(atBandwidth η (M i):ℝ)/M i) atTop (𝓝 (bandwidth η)) := by
  have h := (tendsto_nat_floor_mul_div_atTop
    (div_nonneg (bandwidth_bijective.mapsTo hη).1 (by norm_num : (0:ℝ) ≤ 2))).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
  have hu := h.const_mul 2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  simpa only [atBandwidth,Function.comp_def,← mul_div_assoc] using hu

private theorem shift_limit (hη : η ∈ Icc (0:ℝ) 1) (hm : Tendsto M atTop atTop) (c : ℝ) :
    Tendsto (fun i => shift (M i) (atBandwidth η (M i)) c) atTop
      (𝓝 (bandwidth η - fraction)) := by
  have hd := (bandwidth_limit (by norm_num : (0:ℝ) < 1/6)).comp hm
  rw [bandwidth_sixth] at hd
  have h := ((approach hη hm).sub hd).add ((tendsto_const_div_atTop_nhds_zero_nat c).comp hm)
  rw [add_zero] at h
  exact h.congr fun i => by simp only [shift,Function.comp_def,mul_sub,sub_div,add_div]; rfl

private theorem beyond (hη : η ∈ Ico (0:ℝ) (1/6)) (hm : Tendsto M atTop atTop)
    (hk : Tendsto (fun i => (K i:ℝ)/M i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, scalarDegree (M i) + K i ≤ atBandwidth η (M i) := by
  have hi : η ∈ Icc (0:ℝ) 1 := ⟨hη.1, hη.2.le.trans (by norm_num)⟩
  have ht := bandwidth_strict hi (by norm_num : (1/6:ℝ) ∈ Icc 0 1) hη.2
  rw [bandwidth_sixth] at ht
  have h := hk.const_mul 2
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt (shift_limit hi hm 0) (sub_pos.mpr ht),
    hm.eventually (eventually_gt_atTop 0)] with i he hp
  simp only [shift,add_zero,← mul_div_assoc] at he
  have e := (div_lt_div_iff_of_pos_right (by positivity : 0 < (M i:ℝ))).mp he
  have u : (scalarDegree (M i):ℝ) + K i ≤ atBandwidth η (M i) := by linarith only [e]
  exact_mod_cast u

variable {ω : ℝ → ℝ} {ε : ℕ → ℝ}

/-- An upper modulus of the relative slack above the critical bandwidth. -/
def Upper (ω : ℝ → ℝ) : Prop :=
  ∀ η ∈ Icc (0:ℝ) (1/6), 1-6*η ≤ ω (bandwidth η - fraction)

def Lower (ω : ℝ → ℝ) : Prop :=
  ∀ η ∈ Icc (0:ℝ) (1/6), ω (bandwidth η - fraction) ≤ 1-6*η

theorem Upper.finite (h : Upper ω) (hw : Monotone ω) {m d : ℕ}
    (hm : 0 < m) (hl : scalarDegree m ≤ d) (hu : d ≤ m/2) :
    1-6*bestError m d ≤ ω (shift m d 3) :=
  (h _ ⟨(bestError_mem _ _).1,((pass_iff _ _).mp hl).le⟩).trans (hw (bracket hm hu).2)

theorem Lower.finite (h : Lower ω) (hw : Monotone ω) {m d : ℕ}
    (hm : 0 < m) (hl : scalarDegree m ≤ d) (hu : d ≤ m/2) :
    ω (shift m d (-1)) ≤ 1-6*bestError m d :=
  (hw (bracket hm hu).1.le).trans (h _ ⟨(bestError_mem _ _).1,((pass_iff _ _).mp hl).le⟩)

private theorem slack_limit (hη : η ∈ Icc (0:ℝ) 1) (hm : Tendsto M atTop atTop) :
    Tendsto (fun i => 1-6*bestError (M i) (atBandwidth η (M i))) atTop (𝓝 (1-6*η)) :=
  ((bestError_limit hη hm (Eventually.of_forall fun _ => fits hη _)
    (approach hη hm)).const_mul 6).const_sub 1

/-- Arbitrarily sparse grids suffice. The block threshold and the rounding
allowance are fixed independently of the degree on each grid. -/
theorem upper_iff (hw : Monotone ω) (hc : Continuous ω) (h0 : ω 0 = 0)
    (hm : Tendsto M atTop atTop) (hk : Tendsto (fun i => (K i:ℝ)/M i) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 ≤ ε i) :
    Upper ω ↔ ∀ᶠ i in atTop, ∀ d, scalarDegree (M i) + K i ≤ d → d ≤ M i/2 →
      1-6*bestError (M i) d ≤ ω (shift (M i) d 3) + ε i := by
  constructor
  · intro h
    filter_upwards [hp,hm.eventually (eventually_gt_atTop 0)] with i hi hm'
    exact fun d hl hu => (h.finite hw hm' (by omega) hu).trans (le_add_of_nonneg_right hi)
  intro h η hη
  rcases hη.2.eq_or_lt with rfl|ht
  · rw [bandwidth_sixth,sub_self,h0]; norm_num
  have hi := Icc_subset_Icc_right (show (1:ℝ)/6 ≤ 1 by norm_num) hη
  have hu := ((hc.tendsto _).comp (shift_limit hi hm 3)).add he
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto (slack_limit hi hm) hu
  filter_upwards [h,beyond ⟨hη.1,ht⟩ hm hk] with i h₁ h₂
  exact h₁ _ h₂ (fits hi _)

theorem lower_iff (hw : Monotone ω) (hc : Continuous ω) (h0 : ω 0 = 0)
    (hm : Tendsto M atTop atTop) (hk : Tendsto (fun i => (K i:ℝ)/M i) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 ≤ ε i) :
    Lower ω ↔ ∀ᶠ i in atTop, ∀ d, scalarDegree (M i) + K i ≤ d → d ≤ M i/2 →
      ω (shift (M i) d (-1)) ≤ 1-6*bestError (M i) d + ε i := by
  constructor
  · intro h
    filter_upwards [hp,hm.eventually (eventually_gt_atTop 0)] with i hi hm'
    exact fun d hl hu => (h.finite hw hm' (by omega) hu).trans (le_add_of_nonneg_right hi)
  intro h η hη
  rcases hη.2.eq_or_lt with rfl|ht
  · rw [bandwidth_sixth,sub_self,h0]; norm_num
  have hi := Icc_subset_Icc_right (show (1:ℝ)/6 ≤ 1 by norm_num) hη
  have hu := (slack_limit hi hm).add he
  rw [add_zero] at hu
  apply le_of_tendsto_of_tendsto ((hc.tendsto _).comp (shift_limit hi hm (-1))) hu
  filter_upwards [h,beyond ⟨hη.1,ht⟩ hm hk] with i h₁ h₂
  exact h₁ _ h₂ (fits hi _)

end Exchange
end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
