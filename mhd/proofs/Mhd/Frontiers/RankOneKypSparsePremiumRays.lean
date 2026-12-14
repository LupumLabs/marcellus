import Mhd.Frontiers.RankOneKypSparsePremiumPrice

/-! The mixed certificate gives a quantitative gap for every positive pair of
directions. Only elementary order properties of infima are needed. -/

namespace Mhd.RankOneKypSparsePremium

open RankOneKypStrictTangent (multiplier driftAt penalty penalty_psd)

open Matrix RankOneKypCollisionBase RankOneKypRecoveryBounds

noncomputable section

theorem tangent_nonempty (r : Root) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (n : ℝ) :
    (tangentCosts r d e n).Nonempty := by
  obtain ⟨hs,h₀⟩ := (range_iff mixed).mp mixed_block
  obtain ⟨hl,hu⟩ := mixed_feasible r
  refine ⟨_, (d+e) • mixed + n • (1 : Mat4), (range_iff _).mpr ⟨?_,?_⟩, ?_, ?_, rfl⟩
  · exact (hs.smul _).add (isSymm_one.smul _)
  · simp only [off_add, off_smul, h₀, off_one, smul_zero, add_zero]
  · have h : mixed.PosSemidef := by simpa using hl.add (penalty_psd r)
    convert (h.smul hd).add (hl.smul he) using 1
    module
  · have h : (mixed + driftAt r).PosSemidef := by simpa using hu.add (penalty_psd r)
    convert (h.smul hd).add (hl.smul he) using 1
    module

theorem tangent_bounded (r : Root) (d e n : ℝ) : BddBelow (tangentCosts r d e n) := by
  obtain ⟨A,B,_,_,ha,hb,hL⟩ := multiplier_factors r
  refine ⟨baseCost r d e n, ?_⟩
  intro z hz
  obtain ⟨Y,hy,_,_,h⟩ := (tangent_iff_reduced ha hb hL d e n z).mp hz
  exact sub_nonneg.mp (h ▸ hy.trace_nonneg)

/-- A Euclidean shift changes the objective by n tr L, independently of the
frequency and penalty directions. -/
theorem margin_shift (r : Root) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (n : ℝ) :
    price r d e n = price r d e 0 + n*trace (multiplier r) := by
  obtain ⟨A,B,_,_,ha,hb,hL⟩ := multiplier_factors r
  have shift (z : ℝ) : z ∈ tangentCosts r d e n ↔
      z - n*trace (multiplier r) ∈ tangentCosts r d e 0 := by
    rw [tangent_iff_reduced ha hb hL, tangent_iff_reduced ha hb hL,
      show z - n*trace (multiplier r) - baseCost r d e 0 = z - baseCost r d e n by
        unfold baseCost; ring]
  unfold price
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    apply le_csInf (tangent_nonempty r hd he 0)
    intro y hy
    apply sub_le_iff_le_add.mpr
    exact csInf_le (tangent_bounded r d e n) ((shift _).mpr (by simpa using hy))
  apply le_csInf (tangent_nonempty r hd he n)
  intro y hy
  exact add_le_of_le_sub_right (csInf_le (tangent_bounded r d e 0) ((shift y).mp hy))

private theorem scale_mem {r : Root} {d e n z t : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ tangentCosts r d e n) :
    t*z ∈ tangentCosts r (t*d) (t*e) (t*n) := by
  obtain ⟨X,hX,h₁,h₂,rfl⟩ := hz
  obtain ⟨hs,h₀⟩ := (range_iff X).mp hX
  refine ⟨t • X, (range_iff _).mpr ⟨hs.smul _, by rw [off_smul,h₀,smul_zero]⟩, ?_, ?_, ?_⟩
  · convert h₁.smul ht using 1
    module
  · convert h₂.smul ht using 1
    module
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

theorem homogeneous (r : Root) {d e t : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (n : ℝ) (ht : 0 ≤ t) :
    price r (t*d) (t*e) (t*n) = t * price r d e n := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp only [zero_mul, pure_pencil_price r le_rfl, add_zero]
  unfold price
  have ht' := inv_pos.mpr h
  apply le_antisymm
  · apply (div_le_iff₀' h).mp
    apply le_csInf (tangent_nonempty r hd he n)
    intro z hz
    exact (div_le_iff₀' h).mpr (csInf_le (tangent_bounded r _ _ _) (scale_mem ht hz))
  apply le_csInf (tangent_nonempty r (mul_nonneg ht hd) (mul_nonneg ht he) _)
  intro z hz
  have hz' : t⁻¹ * z ∈ tangentCosts r d e n := by
    simpa only [inv_mul_cancel_left₀ h.ne'] using scale_mem ht'.le hz
  rw [← le_inv_mul_iff₀ h]
  exact csInf_le (tangent_bounded r _ _ _) hz'

theorem subadditive (r : Root) {d e a b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℝ) :
    price r (d+a) (e+b) (m+n) ≤ price r d e m + price r a b n := by
  unfold price
  apply sub_le_iff_le_add.mp
  apply le_csInf (tangent_nonempty r hd he m)
  rintro x ⟨X,hX,x₁,x₂,rfl⟩
  rw [sub_le_comm]
  apply le_csInf (tangent_nonempty r ha hb n)
  rintro y ⟨Y,hY,y₁,y₂,rfl⟩
  apply sub_le_iff_le_add'.mpr
  apply csInf_le (tangent_bounded r _ _ _)
  obtain ⟨sx,hx⟩ := (range_iff X).mp hX
  obtain ⟨sy,hy⟩ := (range_iff Y).mp hY
  refine ⟨X+Y,(range_iff _).mpr ⟨sx.add sy,by rw [off_add,hx,hy,zero_add]⟩,?_,?_,?_⟩
  · convert x₁.add y₁ using 1
    module
  · convert x₂.add y₂ using 1
    module
  rw [Matrix.mul_add, trace_add]
  ring

private theorem axial_upper (r : Root) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    price r a b 0 ≤ a * price r 1 0 0 + b * price r 0 1 0 := by
  have h := subadditive r ha le_rfl le_rfl hb 0 0
  have h₁ := homogeneous r (by norm_num : (0 : ℝ) ≤ 1) le_rfl 0 ha
  have h₂ := homogeneous r le_rfl (by norm_num : (0 : ℝ) ≤ 1) 0 hb
  simp only [mul_zero, mul_one] at h₁ h₂
  simpa only [add_zero, zero_add, h₁, h₂] using h

/-- Split off the largest common mixed direction. This quantifies failure of
additivity for every d,e > 0, including normalized rays and positive margins. -/
theorem mixed_ray_gap (r : Root) {d e : ℝ} (hd : 0 < d) (he : 0 < e) (n : ℝ) :
    price r d e n + 119.7*min d e <
      d * price r 1 0 0 + e * price r 0 1 0 + n * trace (multiplier r) := by
  let t := min d e
  have ht : 0 < t := lt_min hd he
  have ha := sub_nonneg.mpr (min_le_left d e)
  have hb := sub_nonneg.mpr (min_le_right d e)
  have hadd := subadditive r ht.le ht.le ha hb 0 0
  have hs := homogeneous r (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) 0 ht.le
  simp only [mul_zero, mul_one] at hs
  rw [show t + (d - min d e) = d by unfold t; ring,
    show t + (e - min d e) = e by unfold t; ring, add_zero, hs] at hadd
  rw [margin_shift r hd.le he.le n]
  linarith only [hadd, axial_upper r ha hb, mul_lt_mul_of_pos_left (nonadditivity r) ht]

end
end Mhd.RankOneKypSparsePremium
