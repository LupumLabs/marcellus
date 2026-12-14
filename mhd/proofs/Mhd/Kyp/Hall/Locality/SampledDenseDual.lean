import Mhd.Kyp.Hall.Locality.SampledMeanMass

/-!
# A dual bound for full-grid mean mass

The frequencies from s through 3s-1 can each shed one sixth of
their third harmonic without changing their pairing with any trial.
The corrected waves have norm at most 7/8, improving the usual
Dirichlet bound by a fixed proportion as s grows.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Finset Real

namespace DenseDual

variable {m s : ℕ} {g : ℝ → ℝ}

private theorem orth {k : ℕ} (hk : 0 < k) (hu : k < m) :
    ∑ j ∈ range m, cos (k*point m j) = 0 := by
  have h := fold_wave (hk.trans hu) k 0
  rw [if_neg (Nat.not_dvd_of_pos_of_lt hk hu)] at h
  simpa only [fold,point,zero_add] using h

private def pairing (m : ℕ) (g : ℝ → ℝ) (k : ℕ) :=
  ∑ j ∈ range m, 2*cos (k*point m j)*g (point m j)

private theorem pair_wave {k l : ℕ} (hk : 0 < k) (hu : k+l < m) :
    pairing m (fun t => cos (l*t)) k = if k = l then (m:ℝ) else 0 := by
  have he (t : ℝ) : 2*cos (k*t)*cos (l*t) =
      cos (↑(k+l:ℕ)*t) + cos (((k:ℝ)-l)*t) := by
    rw [Nat.cast_add,add_mul,sub_mul,cos_add,cos_sub]
    ring
  simp only [pairing,he,sum_add_distrib,orth (by omega : 0 < k+l) hu,zero_add]
  rcases lt_trichotomy k l with h|h|h
  · rw [if_neg h.ne,← orth (by omega : 0 < l-k) (by omega : l-k < m)]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sub h.le,← cos_neg]
    congr 1
    ring
  · subst l
    simp
  rw [if_neg h.ne',← orth (by omega : 0 < k-l) (by omega : k-l < m),Nat.cast_sub h.le]

private theorem reproduce (hs : 0 < s) (hm : 12*s ≤ m) (hg : Harmonics (3*s-1) g) :
    (∑ j ∈ range m, g (point m j)) + (∑ k ∈ Ico 1 (3*s), pairing m g k) = m*g 0 := by
  induction hg with
  | add _ _ u v =>
    simp only [pairing,mul_add,sum_add_distrib] at *
    linarith only [u,v]
  | scale a _ u =>
    simp only [pairing,mul_left_comm _ a,← Finset.mul_sum] at *
    rw [← mul_add,u]
  | wave l hl =>
    have he (k : ℕ) (hk : k ∈ Ico 1 (3*s)) :
        pairing m (fun t => cos (l*t)) k = if k = l then (m:ℝ) else 0 := by
      obtain ⟨ha,hb⟩ := mem_Ico.mp hk
      exact pair_wave ha (by omega)
    rw [sum_congr rfl he,sum_ite_eq']
    rcases Nat.eq_zero_or_pos l with h|h
    · subst l
      simp
    have hmem : l ∈ Ico 1 (3*s) := mem_Ico.mpr ⟨h,by omega⟩
    simp only [if_pos hmem,orth h (by omega : l < m),
      mul_zero,cos_zero,mul_one,zero_add]

private theorem high_zero (hs : 0 < s) (hm : 12*s ≤ m) (hg : Harmonics (3*s-1) g)
    {k : ℕ} (hk : k ∈ Ico s (3*s)) : pairing m g (3*k) = 0 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  induction hg with
  | add _ _ u v => simp only [pairing,mul_add,sum_add_distrib] at *; rw [u,v,add_zero]
  | scale a _ u => simp only [pairing,mul_left_comm _ a,← Finset.mul_sum] at *; rw [u,mul_zero]
  | wave l hl =>
    rw [pair_wave (by omega) (by omega),if_neg (by omega)]

private theorem corrected (t : ℝ) : |2*cos t - 1/3*cos (3*t)| ≤ 7/4 := by
  rw [cos_three_mul]
  have hx : 0 ≤ 3-cos t^2 := by linarith only [sin_sq_add_cos_sq t,sq_nonneg (sin t)]
  have h := mul_nonneg (sq_nonneg (3-4*cos t^2)) hx
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [h]

private theorem low_bound (m : ℕ) (g : ℝ → ℝ) (k : ℕ) :
    pairing m g k ≤ 2*(∑ j ∈ range m, |g (point m j)|) := by
  rw [pairing,Finset.mul_sum]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le_two (abs_cos_le_one _)) (abs_nonneg _)

private theorem high_bound (hs : 0 < s) (hm : 12*s ≤ m) (hg : Harmonics (3*s-1) g)
    {k : ℕ} (hk : k ∈ Ico s (3*s)) :
    pairing m g k ≤ 7/4*(∑ j ∈ range m, |g (point m j)|) := by
  have he : pairing m g k = pairing m g k - 1/6*pairing m g (3*k) := by
    rw [high_zero hs hm hg hk,mul_zero,sub_zero]
  rw [he,pairing,pairing,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (3:ℝ)]
  have h := mul_le_mul_of_nonneg_right (corrected (k*point m j))
    (abs_nonneg (g (point m j)))
  rw [← abs_mul] at h
  exact le_trans (by apply le_of_eq; ring) ((le_abs_self _).trans h)

private theorem norm_bound (hs : 0 < s) (hm : 12*s ≤ m) (hg : Harmonics (3*s-1) g)
    (hg0 : g 0 = 1) :
    (m:ℝ) ≤ 11/2*s*(∑ j ∈ range m, |g (point m j)|) := by
  let mass := ∑ j ∈ range m, |g (point m j)|
  have hc : (∑ j ∈ range m, g (point m j)) ≤ mass := sum_le_sum fun _ _ => le_abs_self _
  have h₁ : (∑ k ∈ Ico 1 s, pairing m g k) ≤ ((s:ℝ)-1)*(2*mass) := by
    refine (sum_le_sum fun k _ => low_bound m g k).trans_eq ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hs,Nat.cast_one]
  have h₂ : (∑ k ∈ Ico s (3*s), pairing m g k) ≤ 2*(s:ℝ)*(7/4*mass) := by
    refine (sum_le_sum fun _ hk => high_bound hs hm hg hk).trans_eq ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 3*s-s = 2*s by omega,Nat.cast_mul,
      Nat.cast_ofNat]
  have h := reproduce hs hm hg
  rw [hg0,mul_one,← sum_Ico_consecutive _ (show 1 ≤ s from hs) (by omega)] at h
  change (m:ℝ) ≤ 11/2*s*mass
  have hp : 0 ≤ mass := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,hc,h₁,h₂,hp]

end DenseDual

/-- The mean absolute mass at complementary size 3s improves strictly
on the reciprocal Dirichlet count at leading order. -/
theorem denseDual {s n : ℕ} (hs : 0 < s) (hn : 7*s ≤ n) :
    (1:ℝ) ≤ (11/2)*(s:ℝ)*((1+minimumMass (2*n) (n-3*s))/(2*(n:ℝ))) := by
  obtain ⟨g,hg,hg0,he⟩ := (meanMass_min (r := 3*s) (n := n) (by omega) (by omega)).1
  have hp : 0 < n := by omega
  rw [← he,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    DenseDual.norm_bound hs (show 12*s ≤ 2*n by omega) hg hg0

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
