import Mhd.Kyp.Hall.Locality.SampledInverse

/-!
# Zooming in on the full-bandwidth endpoint

At a fixed complementary degree r−1, choose twice the half-size n
so that r/n approximates the missing bandwidth from below. The scaled
mean absolute mass then tends to the same expression on any such ray.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Filter Topology Set

/-- Complementary bandwidth times total absolute mass, including the origin. -/
def denseScale (η : ℝ) := (1-bandwidth η)*(1+η⁻¹)

theorem denseScale_bounds {η : ℝ} (hη : 0 < η) :
    1 ≤ denseScale η ∧ denseScale η ≤ 2 := by
  have hp : 0 < 1+η := by positivity
  have hl := (div_le_iff₀ hp).mp (bandwidth_lower hη)
  have hu := (le_div_iff₀ hp).mp (bandwidth_upper hη)
  unfold denseScale
  constructor <;> field_simp <;> linarith only [hl,hu]

namespace Dense

variable {η : ℝ} {r : ℕ}

def halfSize (η : ℝ) (r : ℕ) := ⌈(1-bandwidth η)⁻¹*(r:ℝ)⌉₊

def scaledMass (r n : ℕ) := (r:ℝ)/n * (1 + minimumMass (2*n) (n-r))

theorem inside (hη : η ∈ Ioo (0:ℝ) 1) :
    0 < bandwidth η ∧ bandwidth η < 1 := by
  have h := Ioo_subset_Icc_self hη
  exact ⟨by simpa only [bandwidth_one] using
    bandwidth_strict h (right_mem_Icc.mpr zero_le_one) hη.2,
    by simpa only [bandwidth_zero] using
      bandwidth_strict (left_mem_Icc.mpr zero_le_one) h hη.1⟩

theorem room (hη : η ∈ Ioo (0:ℝ) 1) (r : ℕ) :
    (r:ℝ) ≤ (1-bandwidth η)*halfSize η r := by
  rw [← div_le_iff₀' (sub_pos.mpr (inside hη).2),div_eq_inv_mul]
  exact Nat.le_ceil _

theorem enough (hη : η ∈ Ioo (0:ℝ) 1) (r : ℕ) : r ≤ halfSize η r := by
  have h := (room hη r).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (sub_le_self _ (inside hη).1.le))
  exact_mod_cast h

theorem scaledMass_limit (hη : η ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun r => scaledMass r (halfSize η r)) atTop (𝓝 (denseScale η)) := by
  let n := halfSize η
  have hd := sub_pos.mpr (inside hη).2
  have hr : Tendsto (fun r : ℕ => (r:ℝ)/n r) atTop (𝓝 (1-bandwidth η)) := by
    have h := (tendsto_nat_ceil_mul_div_atTop (inv_nonneg.mpr hd.le)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [inv_div,inv_inv,Function.comp_def,n,halfSize] using h.inv₀ (inv_ne_zero hd.ne')
  have hm : Tendsto (fun r => 2*n r) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2*n r by have := enough hη r; unfold n; omega) tendsto_id
  have ht : Tendsto (fun r => 2*(((n r-r:ℕ):ℝ))/(2*n r:ℕ)) atTop (𝓝 (bandwidth η)) := by
    have h := hr.const_sub 1
    rw [sub_sub_cancel] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have he : r ≤ n r := enough hη r
    have hn : 0 < n r := hr.trans_le he
    rw [Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  exact hr.mul ((minimumMass_limit (Ioo_subset_Ioc_self hη) hm ht).const_add 1)

end Dense
end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
