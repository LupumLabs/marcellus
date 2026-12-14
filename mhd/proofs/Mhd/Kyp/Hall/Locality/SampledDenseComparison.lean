import Mhd.Kyp.Hall.Locality.SampledDenseScale
import Mhd.Kyp.Hall.Locality.SampledMeanMass
import Mhd.Kyp.Hall.Locality.SampledResample

/-!
# Comparing complementary degrees on unrelated grids

Keep the missing degree fixed while changing the sample count.
Resampling costs at most the reciprocal of the smaller bandwidth.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Set Topology Finset

namespace Dense

theorem compare {r m n : ℕ} (hr : 0 < r) (hm : r ≤ m) (hn : r ≤ n) {b : ℝ}
    (hb : (r:ℝ) ≤ (1-b)*(min m n:ℕ)) :
    b * scaledMass r n ≤ scaledMass r m := by
  obtain ⟨g,hg,h₀,he⟩ := (meanMass_min hr hm).1
  have hmin := (meanMass_min hr hn).2 (show
      (∑ j ∈ range (2*n), |g (point (2*n) j)|) / (2*(n:ℝ)) ∈ _ from ⟨g,hg,h₀,rfl⟩)
  let k := min m n
  have hk : 0 < k := by unfold k; omega
  have h := resample_abs hg (N := 2*k) (m := 2*m) (n := 2*n)
    (by unfold k; omega) (by unfold k; omega) (by unfold k; omega)
  push_cast at h
  rw [he] at h
  have h₁ : 2*(k:ℝ)*b ≤ 2*k-2*((r-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hr,Nat.cast_one]
    unfold k
    linarith only [hb]
  have h₂ : 0 ≤ (1+minimumMass (2*n) (n-r))/(2*(n:ℝ)) := by
    have := (minimumMass_spec (show n-r < 2*n/2 by omega)).2.2.1
    positivity
  have h₃ : 0 ≤ 2*(k:ℝ)-2*((r-1:ℕ):ℝ) := by
    apply sub_nonneg.mpr
    exact_mod_cast (show 2*(r-1) ≤ 2*k by unfold k; omega)
  have ht := (mul_le_mul_of_nonneg_right h₁ h₂).trans
    ((mul_le_mul_of_nonneg_left hmin h₃).trans h)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  unfold scaledMass
  convert mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r) using 1 <;> ring

end Dense

open Dense

theorem denseScale_compare {η ξ : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    min (bandwidth η) (bandwidth ξ) * denseScale η ≤ denseScale ξ := by
  apply le_of_tendsto_of_tendsto
    ((scaledMass_limit hη).const_mul _) (scaledMass_limit hξ)
  filter_upwards [eventually_gt_atTop 0] with r hr
  apply Dense.compare hr (enough hξ r) (enough hη r)
  rcases le_total (halfSize ξ r) (halfSize η r) with h|h
  · rw [min_eq_left h]
    exact (room hξ r).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_right _ _) _) (by positivity))
  rw [min_eq_right h]
  exact (room hη r).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left _ _) _) (by positivity))

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
