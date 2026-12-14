import Mhd.Kyp.Hall.Locality.SampledMeanMass

/-!
# An absolute mean strictly below one half at complementary size two

The normalized linear trial (2+3x)/5 changes sign. Adding the quartic
x²(1-x)²/10 majorizes its absolute value on the whole real line.
The first four nonconstant cosine modes vanish on averaging, leaving
the same bound on every even grid of at least six points.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Finset Real

private theorem dense_majorant (t : ℝ) :
    |(2+3*cos t)/5| ≤ 39/80 + 9/20*cos (1*t) + 1/10*cos (2*t) -
      1/20*cos (3*t) + 1/80*cos (4*t) := by
  rw [one_mul,show (4:ℝ)*t = 2*(2*t) by ring,cos_two_mul (2*t),cos_two_mul t,
    cos_three_mul]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [mul_nonneg (sq_nonneg (cos t+1))
      (add_nonneg (sq_nonneg (cos t-2)) (by norm_num : (0:ℝ) ≤ 4))]
  linarith only [mul_nonneg (sq_nonneg (cos t)) (sq_nonneg (1-cos t))]

private theorem dense_sum {m : ℕ} (hm : 4 < m) :
    ∑ j ∈ range m, |(2+3*cos (point m j))/5| ≤ 39/80*(m:ℝ) := by
  have hz (k : ℕ) (hk : 0 < k) (hu : k ≤ 4) :
      ∑ j ∈ range m, cos (k*point m j) = 0 := by
    have h := fold_wave (by omega : 0 < m) k 0
    rw [if_neg (Nat.not_dvd_of_pos_of_lt hk (hu.trans_lt hm))] at h
    simpa only [fold,point,zero_add] using h
  have h₁ := hz 1 (by decide) (by decide)
  have h₂ := hz 2 (by decide) (by decide)
  have h₃ := hz 3 (by decide) (by decide)
  have h₄ := hz 4 (by decide) (by decide)
  push_cast at h₁ h₂ h₃ h₄
  refine (sum_le_sum (fun j _ => dense_majorant (point m j))).trans_eq ?_
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,h₁,h₂,h₃,h₄,
    sum_const,card_range,nsmul_eq_mul]
  ring

/-- The normalized full mass at degree n-2 is at most 39/80. -/
theorem denseTrial {n : ℕ} (hn : 3 ≤ n) :
    (1 + minimumMass (2*n) (n-2)) / (↑(2*n : ℕ) : ℝ) ≤ 39/80 := by
  have hg : Harmonics (2-1) (fun t => (2+3*cos t)/5) := by
    convert ((Harmonics.const 1 2).add ((Harmonics.wave 1 le_rfl).scale 3)).scale (1/5) using 1
    funext t
    rw [Nat.cast_one,one_mul]
    ring
  have h := (meanMass_min (r := 2) (n := n) (by decide) (by omega)).2
    ⟨_,hg,by norm_num,rfl⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using dense_sum (show 4 < 2*n by omega)

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
