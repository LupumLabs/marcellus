import Mhd.Kyp.Hall.Locality.ContactLine

/-!
# The exact interval of four-entry witnesses

The lower endpoint is the smaller root of the first complementary
diagonal. The upper endpoint is the larger root of the second. Their
order follows from the strictly feasible crossing of the two diagonals.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

namespace Contact

open Real

def lower (s k : ℝ) := 1 - √(1+k*s^2)

def upper (s t k y : ℝ) :=
  s*y-1 + √((s*y-1)^2+k*s^2-2*s*(s+t+y))

variable {s t k y e : ℝ}

private theorem first_factor (hk : 0 < k) (s e : ℝ) :
    first s k e = (e-lower s k)*(1+√(1+k*s^2)-e) := by
  unfold first lower
  linarith only [Real.sq_sqrt (show 0 ≤ 1+k*s^2 by positivity)]

private theorem second_factor (h : 0 < second s t k y (balance s t k)) (e : ℝ) :
    second s t k y e =
      (upper s t k y-e)*(e-(s*y-1)+√((s*y-1)^2+k*s^2-2*s*(s+t+y))) := by
  have hr : 0 ≤ (s*y-1)^2+k*s^2-2*s*(s+t+y) := by
    unfold second edge02 at h
    linarith only [h,sq_nonneg (balance s t k-(s*y-1))]
  unfold second edge02 upper
  linarith only [Real.sq_sqrt hr]

private theorem compare (hk : 0 < k) (hden : 0 < den s t k)
    (hy : y = mix s t k) (e : ℝ) :
    first s k e - second s t k y e =
      2*span s k/den s t k*(e-balance s t k) := by
  have hsp : 0 < span s k := by unfold span; positivity
  rw [hy]
  unfold first second edge02 balance mix
  field_simp
  unfold span den num
  ring

theorem bounds (hk : 0 < k) (hf : 0 < first s k (balance s t k))
    (hh : 0 < second s t k y (balance s t k)) :
    lower s k < balance s t k ∧ balance s t k < upper s t k y := by
  rw [first_factor hk] at hf
  rw [second_factor hh] at hh
  constructor
  · rcases mul_pos_iff.mp hf with h|h
    · exact sub_pos.mp h.1
    · unfold lower at h
      linarith only [h.1,h.2,sqrt_nonneg (1+k*s^2)]
  · rcases mul_pos_iff.mp hh with h|h
    · exact sub_pos.mp h.1
    · unfold upper at h
      linarith only [h.1,h.2,sqrt_nonneg ((s*y-1)^2+k*s^2-2*s*(s+t+y))]

theorem interval (hk : 0 < k) (hden : 0 < den s t k) (hy : y = mix s t k)
    (hf : 0 < first s k (balance s t k))
    (hh : 0 < second s t k y (balance s t k)) :
    0 ≤ first s k e ∧ 0 ≤ second s t k y e ↔
      e ∈ Set.Icc (lower s k) (upper s t k y) := by
  obtain ⟨hl,hu⟩ := bounds hk hf hh
  have h₁ := first_factor hk s e
  have h₂ := second_factor hh e
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · by_contra! hn
      have he : 0 < 1 + √(1+k*s^2)-e := by
        unfold lower at hn
        linarith only [hn,sqrt_nonneg (1+k*s^2)]
      rw [h₁] at ha
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hn) he).not_ge ha
    · by_contra! hn
      have he : 0 < e-(s*y-1)+√((s*y-1)^2+k*s^2-2*s*(s+t+y)) := by
        unfold upper at hn
        linarith only [hn,sqrt_nonneg ((s*y-1)^2+k*s^2-2*s*(s+t+y))]
      rw [h₂] at hb
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hn) he).not_ge hb
  rintro ⟨ha,hb⟩
  have hsp : 0 < span s k := by unfold span; positivity
  have hd : 0 < 2*span s k/den s t k := by positivity
  rcases le_total e (balance s t k) with h|h
  · have he : 0 < 1+√(1+k*s^2)-balance s t k := by
      rw [first_factor hk] at hf
      exact pos_of_mul_pos_right hf (sub_nonneg.mpr hl.le)
    have hf' : 0 ≤ first s k e := by
      rw [h₁]
      exact mul_nonneg (sub_nonneg.mpr ha) (by linarith only [he,h])
    have hc := mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)
    rw [← compare hk hden hy] at hc
    exact ⟨hf',le_trans hf' (sub_nonpos.mp hc)⟩
  · have he : 0 < balance s t k-(s*y-1)+√((s*y-1)^2+k*s^2-2*s*(s+t+y)) := by
      rw [second_factor hh] at hh
      exact pos_of_mul_pos_right hh (sub_nonneg.mpr hu.le)
    have hh' : 0 ≤ second s t k y e := by
      rw [h₂]
      exact mul_nonneg (sub_nonneg.mpr hb) (by linarith only [he,h])
    have hc := mul_nonneg hd.le (sub_nonneg.mpr h)
    rw [← compare hk hden hy] at hc
    exact ⟨le_trans hh' (sub_nonneg.mp hc),hh'⟩

theorem endpoints (hk : 0 < k) (hden : 0 < den s t k) (hy : y = mix s t k)
    (hf : 0 < first s k (balance s t k)) (hh : 0 < second s t k y (balance s t k)) :
    first s k (lower s k) = 0 ∧ 0 < second s t k y (lower s k) ∧
      0 < first s k (upper s t k y) ∧ second s t k y (upper s t k y) = 0 := by
  obtain ⟨hl,hu⟩ := bounds hk hf hh
  have hsp : 0 < span s k := by unfold span; positivity
  have hd : 0 < 2*span s k/den s t k := by positivity
  have h₁ : first s k (lower s k) = 0 := by rw [first_factor hk,sub_self,zero_mul]
  have h₂ : second s t k y (upper s t k y) = 0 := by rw [second_factor hh,sub_self,zero_mul]
  have ha := mul_neg_of_pos_of_neg hd (sub_neg.mpr hl)
  have hb := mul_pos hd (sub_pos.mpr hu)
  rw [← compare hk hden hy,h₁] at ha
  rw [← compare hk hden hy,h₂] at hb
  exact ⟨h₁,by linarith only [ha],by linarith only [hb],h₂⟩

end Contact

open Contact

/-- The entire solution set of the six unscaled inequalities at the selected
contact is a nondegenerate closed line segment parametrized by entry 23. -/
theorem contact_interval {s l t g : ℝ} (hs : 0 < s) (hl : 0 < l) (hg : g = scale s l)
    (hguard : 4/(4+s^2) < g) (ht : -s/2+s/(7*g) < t) (hq : 0 < 1-s*t)
    (hp : quartic s t g = 0) (hd : slope s t g = 0) :
    let k := 2/(7*g)
    let y := mix s t k
    let d := unit s l
    d*lower s k < d*balance s t k ∧ d*balance s t k < d*upper s t k y ∧
      ∀ u p w v, FirstMode.Feasible s l u p w v ↔
        v ∈ Set.Icc (d*lower s k) (d*upper s t k y) ∧
          u = d*edge01 s t k y (v/d) ∧ p = d*edge02 s t y (v/d) ∧
            w = d*edge13 s t y (v/d) := by
  intro k y d
  have hg' : 0 < g := hg.symm ▸ scale_pos hs hl
  have hk : 0 < k := by unfold k; positivity
  have hden : 0 < den s t k := by
    unfold den
    have : 0 < 2-s*t := by linarith
    positivity
  have hd' : 0 < d := unit_pos hs hl
  obtain ⟨hf,hh⟩ := interior hs hguard ht hq hp hd
  obtain ⟨ha,hb⟩ := bounds hk hf hh
  refine ⟨mul_lt_mul_of_pos_left ha hd',mul_lt_mul_of_pos_left hb hd',?_⟩
  intro u p w v
  have hv : v ∈ Set.Icc (d*lower s k) (d*upper s t k y) ↔
      0 ≤ first s k (v/d) ∧ 0 ≤ second s t k y (v/d) := by
    rw [interval hk hden rfl hf hh,Set.mem_Icc,Set.mem_Icc,
      le_div_iff₀ hd',div_le_iff₀ hd',mul_comm d,mul_comm d]
  rw [hv]
  constructor
  · intro h
    have hn : valid s k (u/d) (p/d) (w/d) (v/d) := by
      apply (unscale hs hl hg _ _ _ _).mp
      change FirstMode.Feasible s l (d*(u/d)) (d*(p/d)) (d*(w/d)) (d*(v/d))
      simpa only [mul_div_cancel₀ _ hd'.ne'] using h
    obtain ⟨hu,hp',hw⟩ := line hs hg' hq hp rfl hn
    refine ⟨⟨hn.1.2.1,?_⟩,?_,?_,?_⟩
    · unfold second
      rw [← hp']
      exact hn.2.2.1
    · rw [← hu,mul_div_cancel₀ _ hd'.ne']
    · rw [← hp',mul_div_cancel₀ _ hd'.ne']
    · rw [← hw,mul_div_cancel₀ _ hd'.ne']
  · rintro ⟨⟨h₁,h₂⟩,rfl,rfl,rfl⟩
    have h := lift hs hl hg hq hp hd h₁ h₂
    change FirstMode.Feasible _ _ _ _ _ (d*(v/d)) at h
    rwa [mul_div_cancel₀ _ hd'.ne'] at h

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
