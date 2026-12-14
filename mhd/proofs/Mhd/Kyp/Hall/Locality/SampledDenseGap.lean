import Mhd.Kyp.Hall.Locality.SampledDenseComparison

/-!
# Fixed gaps at the full-bandwidth endpoint

For complementary degree r-1, every grid gives a lower bound and an
upper bound. Pairwise resampling places every lower bound below every
upper bound. Their relative separation vanishes on finer grids.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Dense Filter Set Topology

/-- Limit of scaled full-grid mass at fixed positive gap r. -/
def gapCost (r : ℕ) : ℝ :=
  sSup ((fun n : ℕ => (1-(r:ℝ)/n)*scaledMass r n) '' Ioi r)

variable {r n : ℕ}

private theorem factor_pos (hn : r < n) : 0 < 1-(r:ℝ)/n :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (show 0 < n by omega))).mpr (by exact_mod_cast hn))

private theorem factor_room (hn : r < n) {b : ℝ} (hb : b ≤ 1-(r:ℝ)/n) :
    (r:ℝ) ≤ (1-b)*n := by
  rw [← div_le_iff₀ (Nat.cast_pos.mpr (show 0 < n by omega) : 0 < (n:ℝ))]
  linarith only [hb]

/-- Each grid controls the limiting cost from both sides with a
relative error factor depending only on the missing bandwidth. -/
theorem gapCost_bracket (hr : 0 < r) (hn : r < n) :
    (1-(r:ℝ)/n)*scaledMass r n ≤ gapCost r ∧
    (1-(r:ℝ)/n)*gapCost r ≤ scaledMass r n := by
  let S := (fun m : ℕ => (1-(r:ℝ)/m)*scaledMass r m) '' Ioi r
  have he : (1-(r:ℝ)/n)*scaledMass r n ∈ S := ⟨n,hn,rfl⟩
  have hu : ∀ a ∈ S, a ≤ scaledMass r n / (1-(r:ℝ)/n) := by
    rintro _ ⟨m,hm,rfl⟩
    change r < m at hm
    rw [le_div_iff₀' (factor_pos hn),← mul_assoc]
    apply Dense.compare hr hn.le hm.le
    apply factor_room (lt_min hn hm)
    rcases le_total n m with h|h
    · rw [min_eq_left h]
      exact mul_le_of_le_one_right (factor_pos hn).le (sub_le_self _ (by positivity))
    rw [min_eq_right h]
    exact mul_le_of_le_one_left (factor_pos hm).le (sub_le_self _ (by positivity))
  exact ⟨le_csSup ⟨_,hu⟩ he,(le_div_iff₀' (factor_pos hn)).mp (csSup_le ⟨_,he⟩ hu)⟩

theorem gapCost_limit (hr : 0 < r) :
    Tendsto (Dense.scaledMass r) atTop (𝓝 (gapCost r)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ)).const_sub 1
  rw [sub_zero] at h
  have hl := h.mul_const (gapCost r)
  have hu := tendsto_const_nhds (x := gapCost r) |>.div h one_ne_zero
  rw [one_mul] at hl
  rw [div_one] at hu
  apply hl.squeeze' hu
  · filter_upwards [eventually_gt_atTop r] with n hn
    exact (gapCost_bracket hr hn).2
  filter_upwards [eventually_gt_atTop r] with n hn
  exact (le_div_iff₀' (factor_pos hn)).mpr (gapCost_bracket hr hn).1

/-- In the original error coordinates the restored origin contributes
only r/n to the scaled mass. -/
theorem gapCost_error_limit (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((r:ℝ)/n) / bestError (2*n) (n-r)) atTop (𝓝 (gapCost r)) := by
  have h := (gapCost_limit hr).sub (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  simp only [scaledMass,bestError,if_pos (show n-r < 2*n/2 by omega),
    div_inv_eq_mul]
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
