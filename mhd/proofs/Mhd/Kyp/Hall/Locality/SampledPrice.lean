import Mhd.Kyp.Hall.Locality.SampledFirstWeight
import Mhd.Kyp.Hall.Locality.SampledRadius

/-!
# Physical rate versus the optimal sampled margin

At the first live frequency a minimum-mass rule charges more than one
unit of weight. This compares the rate with the reciprocal square root
of the sampled margin, up to fixed factors and one degree.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Real Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments

variable {m d R : ℕ} {l : ℝ}

def scaledCost (m d : ℕ) (l : ℝ) :=
  (l*sin (π/m)^2)^2 * (1-6*bestError m d)

private theorem cost_floor {g X : ℝ} (hg : 1 ≤ g)
    (hp : 15*g^2 ≤ 32*X*(g-1)) :
    1 < g ∧ 25 < 64*X ∧ 25*(5*g+1) < 64*X*(5*g+1-6) := by
  have h : 1 < g := hg.lt_of_ne (by rintro rfl; linarith only [hp])
  have e : 25*(5*g+1) < 64*X*(5*g+1-6) := by
    linarith only [hp,sq_nonneg (g-1),h]
  refine ⟨h,?_,e⟩
  by_contra! hu
  linarith only [e,mul_le_mul_of_nonneg_right hu (show 0 ≤ 5*g+1-6 by linarith only [h])]

private theorem first_mode [NeZero (2*m)] (hm : 3 ≤ m) {B : Storage m}
    (hs : LiveSymm B) (hw : Weak 0 l B) (k : Fin (m/2)) (hk : k.val = 0) :
    1 ≤ gain l B k ∧ 15*(gain l B k)^2 ≤ 32*(l*sin (π/m)^2)^2*(gain l B k-1) := by
  have e : gap (m := m) k = sin (π/m)^2 := by
    rw [gap,node,show angle m k = 2*(π/m) by simp [angle,hk]; ring]
    linarith only [cos_two_mul' (π/m),sin_sq_add_cos_sq (π/m)]
  obtain ⟨hg,_,_,hp⟩ := gain_bounds hm hs hw k
  exact ⟨hg,by rwa [e] at hp⟩

private theorem first_charge [NeZero (2*m)] (hm : 3 ≤ m) {B : Storage m}
    (hs : LiveSymm B) (hw : Weak 0 l B) (hr : Radius R B) (hd : R/2+1 < m/2)
    (k : Fin (m/2)) (hk : k.val = 0) :
    ∃ w, Moments (R/2+1) (node m) w ∧ mass w = minimumMass m (R/2+1) ∧
      1 < w k ∧ 5*w k*(gain l B k-1) ≤ minimumMass m (R/2+1)-6 := by
  obtain ⟨⟨w,hmom,he⟩,hmin,_⟩ := minimumMass_spec hd
  refine ⟨w,hmom,he,optimal_first_weight (by omega) hmom (by rw [he]; exact hmin) k hk,?_⟩
  have hsum := Finset.single_le_sum (f := fun i => max (w i) 0 * (gain l B i-1))
    (fun i _ => mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (gain_bounds hm hs hw i).1))
    (Finset.mem_univ k)
  linarith only [dual hm hs hw hr hmom,he,hsum,
    mul_le_mul_of_nonneg_right (le_max_left (w k) 0) (sub_nonneg.mpr (gain_bounds hm hs hw k).1)]

theorem cost_necessary [NeZero (2*m)] (hm : 3 ≤ m) {B : Storage m}
    (hs : LiveSymm B) (hw : Weak 0 l B) (hr : Radius R B) :
    25 < 64*scaledCost m (R/2+1) l := by
  let k : Fin (m/2) := ⟨0,by omega⟩
  obtain ⟨hg,hp⟩ := first_mode hm hs hw k rfl
  obtain ⟨_,h₂,h₃⟩ := cost_floor hg hp
  rw [scaledCost,bestError]
  split
  · next hd =>
    obtain ⟨_,_,_,ha,h⟩ := first_charge hm hs hw hr hd k rfl
    have hmass : 5*gain l B k+1 ≤ minimumMass m (R/2+1) := by
      linarith only [h,mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr hg)]
    have hpos := zero_lt_one.trans_le (minimumMass_spec hd).2.2.1
    field_simp
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr hmass)]
  simpa using h₂

-- Large mass pays for a small gain directly. For larger gains even
-- unit first weight suffices, so the improved bound needs no upper cutoff.
private theorem charge_ratio {g a M : ℝ} (hg : 1 < g) (ha : 1 < a)
    (hw : M ≤ 7 → 6/5 < a) (hc : 5*a*(g-1) ≤ M-6) :
    M*(g-1) < g^2*(M-6) := by
  have ht := sub_pos.mpr hg
  have h : 5*g+1 < M := by linarith only [hc,mul_lt_mul_of_pos_right ha ht]
  have hq : 0 < g^2-(g-1) := by linarith only [sq_nonneg (g-1),hg]
  by_cases hl : 6/5 ≤ g
  · have hp : 5*g+1 ≤ 5*g^2 := by linarith only [hl,sq_nonneg (g-6/5)]
    linarith only [mul_pos (sub_pos.mpr h) hq,mul_le_mul_of_nonneg_right hp ht.le]
  by_cases hu : M ≤ 7
  · have hm : 6*g < M := by linarith only [hc,mul_lt_mul_of_pos_right (hw hu) ht]
    linarith only [mul_pos (sub_pos.mpr hm) hq,mul_pos (show 0 < g by linarith) (sq_pos_of_pos ht)]
  linarith only [mul_pos (sub_pos.mpr (lt_of_not_ge hu)) hq,hl,sq_nonneg (g-6/5)]

/-- The stronger price holds throughout the high-degree tail, including saturation. -/
theorem cost_necessary_high [NeZero (2*m)] (hm : 9 ≤ m) {B : Storage m}
    (hs : LiveSymm B) (hw : Weak 0 l B) (hr : Radius R B)
    (hl : 5/7 ≤ 2*((R/2+1:ℕ):ℝ)/m) :
    15 < 32*scaledCost m (R/2+1) l := by
  let k : Fin (m/2) := ⟨0,by omega⟩
  obtain ⟨hg,hp⟩ := first_mode (by omega) hs hw k rfl
  have ht := (cost_floor hg hp).1
  rw [scaledCost,bestError]
  split
  · next hd =>
    obtain ⟨w,hmom,he,ha,hc⟩ := first_charge (by omega) hs hw hr hd k rfl
    have h := charge_ratio ht ha
      (fun hu => first_weight_of_mass_le_seven hm hl hmom (he.le.trans hu) k rfl) hc
    have hpos := zero_lt_one.trans_le (minimumMass_spec hd).2.2.1
    have hu : 0 ≤ minimumMass m (R/2+1)-6 := hc.trans' (by have := sub_pos.mpr ht; positivity)
    field_simp
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hg)
    linarith only [h,mul_le_mul_of_nonneg_right hp hu]
  simp only [mul_zero,sub_zero,mul_one]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hg)
  linarith only [hp,sq_nonneg (gain l B k-1),hg]

theorem cost_sufficient (hm : 3 ≤ m) (hl : 0 < l) (h : 25 ≤ 2*scaledCost m d l) :
    l ∈ localStrictRates m (2*d) := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨a,ha⟩ := bestError_attained m d
  unfold scaledCost at h
  have he : bestError m d < 1/6 := by
    by_contra! hu
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (l*sin (π/m)^2))
      (show 1-6*bestError m d ≤ 0 by linarith only [hu])]
  exact ⟨hl,inferInstance,strict_of_primal hm ha he hl (by linarith only [h])⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
